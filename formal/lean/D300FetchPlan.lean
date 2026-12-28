import D300FetchVisit
import D300Short

/- The first two exchanges are conditional changes of name, since
   the operands are distinct. Return blocks address the same names. -/
namespace ReturnFocus.D300Fetch
open Formula (Bits)
open Locality (Op Port)
open D300Cert (Within)
open D300Formula (Raw Reads)
open Route (Pos exchange)
open AlignedRoute (stride)

variable {n p r h : Nat} {R : Bits n → Prop} {z : Bits n → Nat}
  {s t : Bits n → Pos p r}

theorem after_swap (u : Port) (ne : ∀ x, R x → s x ≠ t x)
    (cond : Within R h (fun x => .y u = t x))
    (F : Bits n → Pos p r → Prop)
    (hs : Within R h (fun x => F x (s x))) (ht : Within R h (fun x => F x (t x))) :
    Within R (h+2) (fun x => F x (exchange (.y u) (s x) (t x))) := by
  apply ((cond.and hs).or (cond.neg.and ht)).congr
  intro x hx
  by_cases he : .y u = t x <;> simp [exchange,he,ne x hx]

theorem Source.next (hs : Source R h z s) (ht : Source R h z t)
    (u : Port) (ne : ∀ x, R x → s x ≠ t x) :
    Source R (h+2) z (fun x => exchange (.y u) (s x) (t x)) := by
  constructor
  · exact fun v => after_swap u ne (ht.port u) (fun _ i => .y v = i) (hs.port v) (ht.port v)
  · exact fun v g hg => after_swap u ne ((ht.port u).raise (Nat.le_add_right h 3))
      (fun x i => AlignedRoute.accessAt v i (z x % stride p) = g)
      (hs.read v g hg) (ht.read v g hg)

/-- The eight addresses of a plan. The last address and any larger
    address are idle. -/
def mux (a b c d : Op) : Nat → Op
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => c
  | 5 => b
  | 6 => a
  | _+7 => .nop

theorem mux_hit (a b c d g : Op) (hg : g ≠ .nop) (k : Nat) :
    mux a b c d k = g ↔
      ((k = 2 ∨ k = 4) ∧ c = g) ∨
      ((k = 1 ∨ k = 5) ∧ b = g) ∨
      ((k = 0 ∨ k = 6) ∧ a = g) ∨
      (k = 3 ∧ d = g) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => simp [mux,Ne.symm hg]

def center (d : Op) (o : Nat) : Op := if o = 0 then d else .nop

/-- Order the alternatives by dependency depth. The third arm is
    on the outside, so only two gates follow its access test. -/
theorem mux_read (p : Nat) (hz : Raw z) (hn : n ≤ 2^h)
    (a b c : Bits n → Op) (d g : Op) (hg : g ≠ .nop)
    (ha : Within R (h+3) (fun x => a x = g))
    (hb : Within R (h+5) (fun x => b x = g))
    (hc : Within R (h+7) (fun x => c x = g)) :
    Within R (h+9) (fun x =>
      mux (a x) (b x) (c x) (center d (z x % stride p)) (z x / stride p) = g) := by
  have part (u : Nat) : Within R h (fun x => z x / stride p = u) :=
    .ofReads ((hz.div (2*p+6)).eq_const hn u)
  have both (u v : Nat) := (part u).or (part v)
  have zero : Within R h (fun x => z x % stride p = 0) :=
    .ofReads ((hz.mod (2*p+6)).eq_const hn _)
  have cd : Within R (h+1) (fun x => center d (z x % stride p) = g) := by
    apply (zero.and (Within.constant (d = g))).congr
    intro x _
    by_cases e : z x % stride p = 0 <;> simp [center,e,Ne.symm hg]
  have rd := ((part 3).raise (Nat.le_add_right h 1)).and cd
  have ra := ((both 0 6).raise (show h+1 ≤ h+3 by omega)).and ha
  have rb := ((both 1 5).raise (show h+1 ≤ h+5 by omega)).and hb
  have rc := ((both 2 4).raise (show h+1 ≤ h+7 by omega)).and hc
  have h₁ := ra.or (rd.raise (by omega))
  have h₂ := rb.or (h₁.raise (by omega))
  apply (rc.or (h₂.raise (by omega))).congr
  exact fun _ _ => (mux_hit _ _ _ _ _ hg _).symm

#check Source.next
#check mux_read
#print axioms after_swap
#print axioms Source.next
#print axioms mux_hit
#print axioms mux_read
end ReturnFocus.D300Fetch
