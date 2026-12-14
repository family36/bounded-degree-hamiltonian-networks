import ShearSelect
import GuardScan
import PinScan
import ShearAddress

/-! From the fields of one shear and a time address to an observation
of the actual hardware letter.  All costs are functions of the query
bound alone, not of the clock width, job count, or data dimension. -/
namespace ReturnFocus.ShearScan
open ClockCycle ScanKit ShearIndex
open BeforeAfter (Shear Mode)
open AlignedScan (Readable mix)
open SeedLower (Job)
open Decoder (label predicate)
open GuardScan (path)
open Locality (Op)

variable {n B C D p r h : Nat}
variable {u l q i : State n → Nat} {g : State n → Sh p} {j : State n → Job p}

abbrev pick (h : Nat) (u : State n → Nat) := fun x => predicate (path h (u x))
abbrev ds (g : State n → Sh p) := fun x => (g x).dst.val
abbrev ss (g : State n → Sh p) := fun x => (g x).src.val

theorem pick_field (h : Nat) (hu : Field B u) : Field B (pick h u) :=
  fun z => GuardScan.predicate_all (hu.bits (2*h)) z

theorem fixed_label (v : Guard.Frame Carry.Four) (test : Guard.Frame Carry.Four → Bool)
    (hh : h ≤ n) (hu : Field B u) :
    Cheap (B+18) (fun x => test (label v (path h (u x)))) := by
  have ht := GuardScan.label_test v test (hu.bits (2*h))
  apply ht.monotone (by omega)
  have hb := Nat.mul_le_mul (show h ≤ n+2 by omega) (ScanKit.plus_two n B)
  rw [← Nat.pow_succ'] at hb
  exact Nat.le_trans hb (Nat.pow_le_pow_right (by omega) (by omega))

def detail (B : Nat) := 80*B+4*(B+18)+1000
def pinCost (B : Nat) := PinScan.cost (max (PinScan.localCost (detail B)) (60*B+500))

theorem pin_cheap (a : Assign p r) (ha : ∀ w, (a w).val = Carry.edge w.val)
    (e : Fin n) (hh : h ≤ n) (hu : Field B u) (hi : Field B i) (hi' : ∀ x, i x < 2^12)
    (v : Guard.Frame Carry.Four) (rd : Reads B (pick h u) l (ds g) (ss g))
    (cap : Room (64+r) (3^p-1) (pick h u) l (ds g) (ss g)) :
    Readable (pinCost B) (fun x => pinAt a (l x) (g x) v (path h (u x)) (i x)) := by
  let f := fun x => (select a (enough r) (l x) (g x) (pick h u x)).f
  let V := fun x => label v (path h (u x))
  let w : State n → PinScan.Local 6 := fun x =>
    (Leaf.lower (Leaf.gated Leaf.four (V x) (f x)))[i x]?
  have hvf (test : Guard.Frame Carry.Four → (Leaf.Pair → Bool) → Bool) :
      Cheap (detail B) (fun x => test (V x) (f x)) := by
    have ht := truth_cheap e rd cap (fun y x => test (V x) y)
      (fun y => fixed_label v (fun V' => test V' y) hh hu)
    apply ht.congr
    intro x
    exact congrArg (test (V x)) (selected a ha (enough r) (pick h u x) (l x) (g x)).2.2.symm
  have hw (t : PinScan.Local 6 → Bool) : Cheap (PinScan.localCost (detail B)) (fun x => t (w x)) :=
    PinScan.localRead Leaf.four V f i hvf (hi.raise (by unfold detail; omega)) hi' t
  exact PinScan.readable w (pins a (enough r) g l (pick h u))
    (fun t => (hw t).raise (Nat.le_max_left _ _))
    (fun z => (pins_field e a ha (enough r) rd cap z).raise (Nat.le_max_right _ _))
    (Nat.le_refl _)

/-! A finite bank of outputs.  Use a default none, including rows 6,7
of the eight-position physical frame table. -/

def muxCost (m B C : Nat) := C + m * (2*(2*(max B 0+6)+1)+C+3)

theorem mux_readable (e : Fin n) (hq : Field B q) (sq : SmallNat q) (m : Nat)
    (hm : m ≤ 2^n) (rows : Nat → State n → AlignedRoute.Slot p r)
    (hr : ∀ z, Readable C (rows z)) :
    Readable (muxCost m B C) (fun x => if q x < m then rows (q x) x else none) := by
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero,ite_false]
    exact Readable.const _
  | succ m ih =>
    have sm : SmallNat (fun _ : State n => m) := fun _ => hm
    have ht := hq.eq (Field.const (B:=0) m) e sq sm
    have hv := Readable.mux ht (hr m) (ih (by omega))
    apply (hv.raise (show _ ≤ muxCost (m+1) B C by
      unfold mix muxCost; rw [Nat.succ_mul m]; omega)).congr
    intro x
    by_cases hs : q x = m
    · simp [hs]
    · simp only [hs,decide_false,Bool.false_eq_true,ite_false]
      by_cases ht : q x < m
      · rw [ite_eq_left ht,ite_eq_left (by omega)]
      · rw [ite_eq_right ht,ite_eq_right (by omega)]

def halfCost (B : Nat) := muxCost 8 B (mix B (pinCost B) (pinCost B))

theorem half_cheap (a : Assign p r) (ha : ∀ w, (a w).val = Carry.edge w.val)
    (e : Fin n) (hh : h ≤ n) (h8 : 8 ≤ 2^n)
    (hu : Field B u) (hi : Field B i) (hi' : ∀ x, i x < 2^12)
    (hq : Field B q) (hq' : ∀ x, q x < 8) (hs : Cheap B (fun x => (g x).sign))
    (rd : Reads B (pick h u) l (ds g) (ss g))
    (cap : Room (64+r) (3^p-1) (pick h u) l (ds g) (ss g)) :
    Readable (halfCost B)
      (fun x => halfAt a (l x) (g x) (q x) (path h (u x)) (i x)) := by
  let rows := fun z x => halfAt a (l x) (g x) z (path h (u x)) (i x)
  have sq : SmallNat q := fun x => Nat.lt_of_lt_of_le (hq' x) h8
  let cell := fun (b : Bool) (z : Nat) x =>
    match (ShearGate.frames b)[z]? with
    | none => none
    | some v => pinAt a (l x) (g x) v (path h (u x)) (i x)
  have hc (b : Bool) (z : Nat) : Readable (pinCost B) (cell b z) := by
    unfold cell
    cases (ShearGate.frames b)[z]? with
    | none => exact Readable.const _
    | some v => exact pin_cheap a ha e hh hu hi hi' v rd cap
  have row (z : Nat) : Readable (mix B (pinCost B) (pinCost B)) (rows z) := by
    apply (Readable.mux hs (hc true z) (hc false z)).congr
    intro x
    unfold rows halfAt
    cases (g x).sign <;> rfl
  exact (mux_readable e hq sq 8 h8 rows row).congr (fun x => by rw [ite_eq_left (hq' x)])

def advance {m : Nat} : Mode m → Nat
  | .opened => m+1
  | .first c => c.val+1

theorem advance_le {m : Nat} (v : Mode m) : advance v ≤ m+1 := by
  cases v with
  | opened => exact Nat.le_refl _
  | first c => exact c.isLt

theorem advance_field (e : Fin n) (hj : Easy B j) (hw : 3^p+2 < 2^n) :
    Field (5*B+12) (fun x => advance (j x).1) := by
  have hpos : 0 < 3^p := Nat.pow_pos (by decide)
  have sl : SmallNat (fun x => limit (j x).1) := fun x => by
    dsimp only; have := limit_le (j x).1; omega
  have s1 : SmallNat (fun _ : State n => 1) := fun _ => by dsimp only; omega
  have hm := hj.2.1.add (Field.const (B:=0) 1) e sl s1
  have hf := Field.mux hj.1 hj.2.1 hm
  apply (hf.raise (by omega : _ ≤ 5*B+12)).congr
  intro x
  cases (j x).1 <;> rfl

theorem headroom (hr : r < 10*3^p) (hn : 2*h+2*p+25 < n) :
    8*(2^h+(64+r)+(3^p-1)+128) < 2^n := by
  have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+10 ≤ n by omega)
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*p+10 ≤ n by omega)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (show 20 ≤ n by omega)
  have hd := SeedLower.ternary_bound p
  rw [Nat.pow_add] at ha hb
  omega

theorem room (hr : r < 10*3^p) (hn : 2*h+2*p+25 < n)
    (hl : ∀ x, l x ≤ 3^p-1+1) (u : State n → Nat) (g : State n → Sh p) :
    Room (64+r) (3^p-1) (pick h u) l (ds g) (ss g) := by
  refine ⟨?_,hl,fun x => Nat.le_of_lt_succ (g x).dst.isLt,
    fun x => Nat.le_of_lt_succ (g x).src.isLt⟩
  intro x
  have h1 := headroom hr hn
  have h2 : pick h u x < 2^h := GuardScan.pred_fits h u x
  omega

def gateCost (B : Nat) := mix B (mix B 0 (halfCost (5*B+12))) (halfCost B)

theorem gate_cheap (a : Assign p r) (ha : ∀ w, (a w).val = Carry.edge w.val)
    (hr : r < 10*3^p) (hn : 2*h+2*p+25 < n)
    (hu : Field B u) (hi : Field B i) (hi' : ∀ x, i x < 2^12)
    (hq : Field B q) (hq' : ∀ x, q x < 8) (hj : Easy B j)
    {s : State n → Bool} (hs : Cheap B s) :
    Readable (gateCost B)
      (fun x => gateAt a (j x) (s x) (q x) (path h (u x)) (i x)) := by
  let e : Fin n := ⟨0,by omega⟩
  have hh : h ≤ n := by omega
  have hpos : 0 < 3^p := Nat.pow_pos (by decide)
  have hhpos := Nat.two_pow_pos h
  have h8 : 8 ≤ 2^n := by have := headroom hr hn; omega
  have hw : 3^p+2 < 2^n := by have := headroom hr hn; omega
  let g := fun x => (j x).2
  let g' := fun x => ShearGate.rev (g x)
  have cap := room hr hn (fun x => limit_le (j x).1) u g
  have cap' := room hr hn (fun x => advance_le (j x).1) u g'
  have h1 := half_cheap a ha e hh h8 hu hi hi' hq hq' hj.2.2.2.2
    ⟨pick_field h hu,hj.2.1,hj.2.2.1,hj.2.2.2.1⟩ cap
  have he : B ≤ 5*B+12 := by omega
  have hs' : Cheap (5*B+12) (fun x => (g' x).sign) := hj.2.2.2.2.neg.raise he
  have h2 := half_cheap a ha e hh h8 (hu.raise he) (hi.raise he) hi' (hq.raise he) hq' hs'
    ⟨pick_field h (hu.raise he),advance_field e hj hw,
      hj.2.2.1.raise he,hj.2.2.2.1.raise he⟩ cap'
  have h3 := Readable.mux hj.1 (Readable.const (B:=0) none) h2
  apply (Readable.mux hs h3 h1).congr
  intro x
  unfold g' g gateAt
  cases (j x).1 <;> cases s x <;> rfl

/-- One uniform query bound, including the test for the outer padding. -/
def cost (B : Nat) := mix (max B 0+6) (AlignedScan.cost (max (gateCost B) B)) 0

theorem job_test (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hn : 2*h+2*p+25 < n) (j : State n → Job p) (t : State n → Nat)
    (hj : Easy B j) (ht : Field B t) (st : SmallNat t) (test : Op → Bool) :
    Cheap (cost B) (fun x => test
      (((job (Carry.baseAssign p r hr hc) h (j x))[t x]?).getD .nop)) := by
  let a := Carry.baseAssign p r hr hc
  have hi : Field B (fun x => iOf p (t x)) := (ht.shift (AlignedRoute.d p)).clip 12
  have hu : Field B (fun x => pathOf p h (t x)) := (ht.shift (2*p+21)).clip (2*h)
  have hq : Field B (fun x => qOf p h (t x)) := (ht.shift (2*p+21+2*h)).clip 3
  have hs : Cheap B (fun x => sOf p h (t x)) := ht _
  have hz : Field B (fun x => zOf p (t x)) := ht.clip (AlignedRoute.d p)
  have hg := gate_cheap a (fun _ => rfl) hr hn hu hi (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
    hq (fun _ => Nat.mod_lt _ (Nat.two_pow_pos 3)) hj hs
  have hv := AlignedScan.lookup_cheap hr (by unfold AlignedRoute.d; omega)
    (hg.raise (Nat.le_max_left (gateCost B) B)) (hz.raise (Nat.le_max_right _ _))
    (st.clip (AlignedRoute.d p)) test
  let e : Fin n := ⟨0,by omega⟩
  have sW : SmallNat (fun _ : State n => jobWidth p h) := fun _ => by
    dsimp only
    rw [jobWidth_two]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hn
  have check := ht.lt (Field.const (B:=0) _) e st sW
  apply (check.split hv (ScanKit.fix n 0 (test Op.nop))).congr
  intro x
  rw [job_at _ _ hr]
  simp only [decide_eq_true_eq]
  split <;> rfl

#print axioms pick_field
#print axioms pin_cheap
#print axioms half_cheap
#print axioms gate_cheap
#print axioms job_test
end ReturnFocus.ShearScan
