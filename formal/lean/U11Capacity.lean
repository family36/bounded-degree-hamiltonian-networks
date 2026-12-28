import U11Growth
import WordCost
import DWordCapacity

/- Bounds for the two fixed physical widths. The standard estimate counts
   one job allowance per pair in each sweep. The short estimate charges
   both fixed terms and the full six-sector budget at the new exponent. -/
namespace ReturnFocus.U11Capacity
open Hierarchy (s)
open D300
open DWordCap (B)
open U11Formula (g)
open WordCost (budget J V)

variable {p q r u m a t T n : Nat}

def W : Nat := 156
def U : Nat := 158

def physical (p r : Nat) : Nat :=
  let n := 3^p - 1
  1 + (n + n + n + n) * J p + budget p r * V p r

theorem monotone (hp : p ≤ q) (hr : r ≤ u) :
    budget p r ≤ budget q u ∧ physical p r ≤ physical q u := by
  have h3 : 3^p ≤ 3^q := Nat.pow_le_pow_right (by decide) hp
  have hn : 3^p-1 ≤ 3^q-1 := by omega
  have h4 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn hn) hn) hn
  have hj : J p ≤ J q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp)
  have hv : V p r ≤ V q u := by unfold V; omega
  have hb := (WordCost.monotone hp hr).1
  exact ⟨hb, Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) (Nat.mul_le_mul h4 hj))
    (Nat.mul_le_mul hb hv)⟩

/-- The endpoint is for the rectangular bound on r. No assertion that
    filling an actual m realizes this particular r is needed. -/
theorem standard_endpoint :
    let r := 10*3^19-1
    2^103 < budget 19 r + 3 ∧ budget 19 r + 3 ≤ 2^104 ∧
    2^(W-1) < physical 19 r ∧ physical 19 r ≤ 2^W := by
  decide

theorem capacity (hp : p ≤ 19) (hr : r < 10*3^p) :
    budget p r + 3 ≤ 2^W ∧ physical p r ≤ 2^W := by
  have h3 : 3^p ≤ 3^19 := Nat.pow_le_pow_right (by decide) hp
  have htop : r ≤ 10*3^19-1 := by omega
  obtain ⟨hl,he⟩ := monotone hp htop
  have hw : 2^104 ≤ 2^W := by decide
  exact ⟨Nat.le_trans (Nat.add_le_add_right hl 3)
    (Nat.le_trans standard_endpoint.2.1 hw), Nat.le_trans he standard_endpoint.2.2.2⟩

theorem reserve (hp : 7 ≤ p) : W+64 ≤ 2*3^p :=
  Nat.le_trans (show W+64 ≤ 2*3^7 by decide)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hp))

def Q (a t : Nat) : Nat := 224 * (4*s a+1) * 4^(19+g t)

theorem charges (ha : a ≤ 9) (ht : t ≤ 10) :
    Q a t ≤ Q 9 10 ∧ gates a ≤ gates 9 ∧ headCost a ≤ headCost 9 ∧ incCost a ≤ incCost 9 := by
  have hs : s a ≤ s 9 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ha)
  have he := U11Formula.g_mono ht
  have hq : Q a t ≤ Q 9 10 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 224 (by omega))
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left he 19))
  exact ⟨hq,(DWordCap.charges ha ht).2⟩

theorem short_endpoint :
    2^(U-1) < stageCost 9 (B * 2 * (Q 9 10 + gates 9)) ∧
      stageCost 9 (B * 2 * (Q 9 10 + gates 9)) ≤ 2^U := by
  unfold stageCost B Q headCost incCost gates s U
  rw [U11Formula.g_top]
  decide

theorem tail (h : Root p a t T) (hl : 411 ≤ p) (hp : p < 510) :
    2^(U-1) < stageCost a (B * 2 * (Q a t + gates a)) := by
  obtain ⟨ha,ht⟩ := DWordCap.tail h hl hp
  rw [ha,ht]
  exact short_endpoint.1

theorem short_capacity (h : Root p a t T) (hp : p < 510) :
    stageCost a (B * 2 * (Q a t + gates a)) ≤ 2^U ∧
      U < s a ∧ U + s a < 192*p := by
  obtain ⟨ha,ht⟩ := D299.short_parameters h hp
  obtain ⟨hq,hg,hh,hi⟩ := charges ha ht
  have hb := Nat.mul_le_mul_left (B * 2) (Nat.add_le_add hq hg)
  have hcost := Nat.add_le_add (Nat.add_le_add hh hb) hi
  refine ⟨Nat.le_trans hcost short_endpoint.2, ?_⟩
  have hl := h.lower
  have hu := h.upper
  have hs := h.size
  unfold U
  omega

theorem fits (hn : n ≤ B)
    (hc : stageCost a (B * 2 * (Q a t + gates a)) ≤ 2^U) :
    stageCost a (n * (2 * (Q a t + gates a))) ≤ 2^U := by
  rw [Nat.mul_assoc B] at hc
  have hm := Nat.mul_le_mul_right (2 * (Q a t + gates a)) hn
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hm _) _) hc

/-- Check the remainder with the chosen widths on both half-open bands.
    Here u is the entire reserved prefix, including s a on the short band. -/
theorem fill (hp : 7 ≤ p) (lo : 4*3^p ≤ m) (hi : m < 12*3^p)
    (hu : u+64 ≤ 2*3^p) :
    ∃ r, u+(2*3^p+64+r) = m ∧ r < 10*3^p ∧ 10*3^p < 16*(2*3^p/3-64) :=
  ⟨m-(u+(2*3^p+64)), by omega, by omega, WordCost.mask hp⟩

theorem standard_fill (hp : 7 ≤ p) (lo : 4*3^p ≤ m) (hi : m < 12*3^p) :
    ∃ r, W+(2*3^p+64+r) = m ∧ r < 10*3^p ∧ 10*3^p < 16*(2*3^p/3-64) :=
  fill hp lo hi (reserve hp)

theorem short_fill (h : Root p a t T) (hp : p < 510)
    (lo : 4*3^p ≤ m) (hi : m < 12*3^p) :
    ∃ r, U+s a+(2*3^p+64+r) = m ∧ r < 10*3^p ∧ 10*3^p < 16*(2*3^p/3-64) := by
  have hs := h.size
  have hu := (short_capacity h hp).2.2
  have hc := Hierarchy.cube (k:=p) (by omega)
  have hx : 192 ≤ p^2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hs 2)
  have hv := Nat.mul_le_mul_right p hx
  rw [← Nat.pow_succ] at hv
  have hscale : 192*p ≤ 3^p := Nat.le_trans hv hc
  exact fill (by omega) lo hi (by omega)

#check W
#check U
#check physical
#check monotone
#check standard_endpoint
#check capacity
#check reserve
#check Q
#check charges
#check short_endpoint
#check tail
#check short_capacity
#check fits
#check fill
#check standard_fill
#check short_fill
#print axioms W
#print axioms U
#print axioms physical
#print axioms monotone
#print axioms standard_endpoint
#print axioms capacity
#print axioms reserve
#print axioms Q
#print axioms charges
#print axioms short_endpoint
#print axioms tail
#print axioms short_capacity
#print axioms fits
#print axioms fill
#print axioms standard_fill
#print axioms short_fill
end ReturnFocus.U11Capacity
