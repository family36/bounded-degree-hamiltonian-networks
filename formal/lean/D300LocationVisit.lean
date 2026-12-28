import D300LocationAffine
import D300FetchArg

namespace ReturnFocus.D300Location
open Formula (Bits)
open D300 (Root scanWidth)
open D300Formula (Raw signed)
open D300Cert (Within)
open D300Digits (Short lt4 le4 eq4)
open D300Fetch (Arg pin dist)
open AlignedRoute (stride)
open Route (site)
variable {p r a n t T : Nat} {R : Bits n → Prop} {o d z : Bits n → Nat}

def Visit (exactHit : Bool) (o d : Nat) : Prop :=
  if exactHit then o = 2*d else o < 4*d+1

theorem shifted (ho : Raw o) (hb : ∀ x, R x → o x < 2^(scanWidth p - 2))
    (j : Nat) (hj : j ≤ 2) : Short R p (fun x => o x * 2^j) := by
  refine ⟨ho.mul j,?_⟩
  intro x hx
  have hh := Nat.mul_lt_mul_of_pos_right (hb x hx) (Nat.two_pow_pos j)
  rw [← Nat.pow_add] at hh
  exact Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) (by unfold scanWidth; omega))

theorem scaled_two (s : Bool) (y : Nat) :
    signed (!s) (y * 2^1) = -2 * signed s y := by
  cases s <;> simp [signed] <;> omega

theorem scaled_four (s : Bool) (y : Nat) :
    signed (!s) (y * 2^2) = -4 * signed s y := by
  cases s <;> simp [signed] <;> omega

theorem short_visit (h : Root p a t T) (ho : Short R p o) (hd : Affine R p d)
    (b : Bool) : Within R (7+4*t) (fun x => Visit b (o x) (d x)) := by
  obtain ⟨X,Y,hx,hy,hb,sx,sy,c,he⟩ := hd
  have hu (j) (hj : j ≤ 2) := shifted hx (fun i hi => (hb i hi).1) j hj
  have hv (j) (hj : j ≤ 2) := shifted hy (fun i hi => (hb i hi).2) j hj
  cases b with
  | true =>
    apply (eq4 h ho (hu 1 (by decide)) (hv 1 (by decide)) Short.zero
      false (!sx) (!sy) false (-2*c)).congr
    intro x r
    have := he x r
    simp only [scaled_two,Visit,↓reduceIte]
    change (o x : Int) + -2*signed sx (X x) + -2*signed sy (Y x) + (0 : Int) + -2*c = 0 ↔ _
    omega
  | false =>
    apply ((le4 h ho (hu 2 (by decide)) (hv 2 (by decide)) Short.zero
      false (!sx) (!sy) false (-4*c)).raise (show 6+4*t ≤ 7+4*t by omega)).congr
    intro x r
    have := he x r
    simp only [scaled_four,Visit,Bool.false_eq_true,↓reduceIte]
    change (o x : Int) + -4*signed sx (X x) + -4*signed sy (Y x) + (0 : Int) + -4*c ≤ 0 ↔ _
    omega

theorem distance_bound (hr : r < 10*3^p) (i : Route.Pos p r) : dist i ≤ 10*3^p := by
  cases i with
  | y _ => exact Nat.zero_le _
  | tape i =>
    have hi := i.isLt
    change i.val ≤ _
    omega
  | cell i _ =>
    have hi : i.val < 3^p := i.isLt
    change i.val ≤ _
    omega

/-- Filter an oversized offset before applying signed4_on. The mask
    is paired with the region guard so the full conjunction costs two
    levels above a strict numerical comparison. -/
theorem visit_piece (h : Root p a t T) (hn : n ≤ 2^T) (hz : Raw z)
    {B : Bits n → Prop} (hb : Within R (6+4*t) B)
    (ha : Affine (fun x => R x ∧ B x) p d)
    (hd : ∀ x, R x → B x → d x ≤ 10*3^p) (b : Bool) :
    Within R (8+4*t) (fun x => B x ∧ Visit b (z x % stride p) (d x)) := by
  let o := fun x => z x % stride p
  have ho : Raw o := hz.mod (2*p+6)
  have ht := h.bounds.2.2.2.2
  have hm : Within R (6+4*t) (fun x => o x < 2^(scanWidth p)) :=
    (Within.ofReads (ho.lt_pow hn _)).raise (by omega)
  have hg := (hb.and hm).raise (show 6+4*t+1 ≤ 7+4*t by omega)
  have hs : Short (fun x => R x ∧ (B x ∧ o x < 2^(scanWidth p))) p o :=
    ⟨ho,fun _ hx => hx.2.2⟩
  have he := short_visit h hs (ha.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)) b
  apply ((hg.andRight he).raise (show 7+4*t+1 ≤ 8+4*t by omega)).congr
  intro x hx
  change (B x ∧ o x < 2^(scanWidth p)) ∧ Visit b (o x) (d x) ↔ B x ∧ Visit b (o x) (d x)
  refine ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,?_⟩,e.2⟩⟩
  have hd' := hd x hx e.1
  have fit := Nat.lt_of_lt_of_le (spare_width p)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (scanWidth p) 2))
  have hv := e.2
  unfold Visit at hv
  split at hv <;> omega

theorem visit (h : Root p a t T) (hn : n ≤ 2^T) (hz : Raw z)
    (ha : Affine R p d) (hd : ∀ x, R x → d x ≤ 10*3^p) (b : Bool) :
    Within R (8+4*t) (fun x => Visit b (z x % stride p) (d x)) :=
  (visit_piece h hn hz (Within.constant True) (ha.mono (fun _ hx => hx.1))
    (fun x hx _ => hd x hx) b).congr (fun _ _ => by simp only [true_and])

theorem visit_split (h : Root p a t T) (hn : n ≤ 2^T) (hz : Raw z)
    {B : Bits n → Prop} (hb : Within R (6+4*t) B)
    (h1 : Affine (fun x => R x ∧ B x) p d) (h2 : Affine (fun x => R x ∧ ¬ B x) p d)
    (hd : ∀ x, R x → d x ≤ 10*3^p) (b : Bool) :
    Within R (9+4*t) (fun x => Visit b (z x % stride p) (d x)) := by
  have hpos := visit_piece h hn hz hb h1 (fun x hx _ => hd x hx) b
  have hneg := visit_piece h hn hz hb.neg h2 (fun x hx _ => hd x hx) b
  apply ((hpos.or hneg).raise (show 8+4*t+1 ≤ 9+4*t by omega)).congr
  intro x _
  by_cases e : B x <;> simp only [e,not_true_eq_false,not_false_eq_true,
    true_and,false_and,or_false,false_or]

theorem arg_known (h : Root p a t T) (hr : r < 10*3^p)
    (hn : n ≤ 2^T) (hz : Raw z) {i : Bits n → Fin (Route.n p r)}
    (v : Locality.Pin) (hv : ∀ x, R x → pin (site p r (i x)) = v)
    (ha : Affine R p (fun x => dist (site p r (i x)))) : Arg R (9+4*t) z i := by
  have test (b) := (visit h hn hz ha (fun _ _ => distance_bound hr _) b).raise
    (show 8+4*t ≤ 9+4*t by omega)
  refine ⟨fun u => (Within.constant (v=u)).congr (fun x hx => by rw [hv x hx]),
    fun _ => (test true).mono (fun _ hx => hx.1),
    fun _ => (test false).mono (fun _ hx => hx.1)⟩

#check short_visit
#check visit_split
#check arg_known
#print axioms shifted
#print axioms scaled_two
#print axioms scaled_four
#print axioms short_visit
#print axioms distance_bound
#print axioms visit_piece
#print axioms visit
#print axioms visit_split
#print axioms arg_known
end ReturnFocus.D300Location