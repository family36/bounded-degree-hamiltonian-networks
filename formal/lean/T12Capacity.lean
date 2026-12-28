import U11Capacity
import ShearGate

/- Terminal widths for the three-column transport and the prefix reader.
   The estimates include the initial ring, both sweeps or both branch
   directions, and the full logical budget in the standard band. -/
namespace ReturnFocus.T12Capacity
open Hierarchy (s)
open D300 (Root stageCost gates)
variable {p r a t T : Nat}

def W : Nat := 126
def U : Nat := 137
def Q (t T : Nat) := 2 + 8 * 4^(19+U11Formula.g t) * (2*T+1)
def physical (p r : Nat) :=
  let n := 3^p-1
  1 + (n+n+n+n) * (ShearGate.cost (64+r) n * 415) + WordCost.budget p r * (2496 * 415)

theorem standard_endpoint :
    let r := 10*3^19-1
    3^19 ≤ 2^34 ∧ r ≤ 2^34 ∧ WordCost.budget 19 r + 3 ≤ 2^W ∧ physical 19 r ≤ 2^W := by
  decide

theorem capacity (hp : p ≤ 19) (hr : r < 10*3^p) :
    3^p ≤ 2^34 ∧ r ≤ 2^34 ∧ WordCost.budget p r + 3 ≤ 2^W ∧ physical p r ≤ 2^W := by
  let u := 10*3^19-1
  have hm : 3^p ≤ 3^19 := Nat.pow_le_pow_right (by decide) hp
  have hn : 3^p-1 ≤ 3^19-1 := Nat.sub_le_sub_right hm 1
  have hu : r ≤ u := by unfold u; omega
  have hb := (WordCost.monotone hp hu).1
  have h4 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn hn) hn) hn
  have hsum := Nat.add_le_add (Nat.add_le_add_left hu 64) (Nat.succ_le_succ hn)
  have hh : ShearGate.halfCost (64+r) (3^p-1) ≤ ShearGate.halfCost (64+u) (3^19-1) :=
    Nat.mul_le_mul_left 2496 (Nat.mul_le_mul_left 6
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsum 2)))
  have hs := Nat.mul_le_mul_right 415 (Nat.add_le_add hh hh)
  have he : physical p r ≤ physical 19 u :=
    Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) (Nat.mul_le_mul h4 hs))
      (Nat.mul_le_mul_right (2496*415) hb)
  obtain ⟨hcol,htape,hlogic,hphys⟩ := standard_endpoint
  exact ⟨Nat.le_trans hm hcol, Nat.le_trans hu htape,
    Nat.le_trans (Nat.add_le_add_right hb 3) hlogic, Nat.le_trans he hphys⟩

/-- Restrict the long scan via the discrete clock sizes before applying
    minimality of the covering power. -/
theorem parameters (h : Root p a t T) (hp : p < 186) :
    s a ≤ s 8 ∧ t ≤ 9 ∧ T ≤ 14 := by
  have ha : a ≤ 8 := by
    by_cases hlo : 9 ≤ a
    · have hs : s 9 ≤ s a := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hlo)
      have hu := h.upper
      unfold s at hs hu
      omega
    omega
  have hs : s a ≤ s 8 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ha)
  exact ⟨hs, h.short.2 9 (by unfold D300.scanWidth; omega),
    h.long.2 14 (Nat.le_trans hs (by decide))⟩

theorem short_endpoint :
    stageCost 8 (DWordCap.B * 2 * (Q 9 14 + gates 8)) ≤ 2^U := by
  decide

theorem short_capacity (h : Root p a t T) (hp : p < 186) :
    stageCost a (DWordCap.B * 2 * (Q t T + gates a)) ≤ 2^U ∧ U < s a ∧ U + s a < 192*p := by
  obtain ⟨hs,ht,hT⟩ := parameters h hp
  have hg := Nat.add_le_add_left (U11Formula.g_mono ht) 19
  have hq : Q t T ≤ Q 9 14 :=
    Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide : 0 < 4) hg))
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hT))) 2
  have hgate : gates a ≤ gates 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 3)
  have hb := Nat.mul_le_mul_left (DWordCap.B * 2) (Nat.add_le_add hq hgate)
  have hh : D300.headCost a ≤ D300.headCost 8 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 7)) 1
  have hi : D300.incCost a ≤ D300.incCost 8 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)
  refine ⟨Nat.le_trans (Nat.add_le_add (Nat.add_le_add hh hb) hi) short_endpoint, ?_⟩
  have hl := h.lower
  have hu := h.upper
  have hm := h.size
  unfold U
  omega

#check W
#check U
#check Q
#check physical
#check standard_endpoint
#check capacity
#check parameters
#check short_endpoint
#check short_capacity
#print axioms W
#print axioms U
#print axioms Q
#print axioms physical
#print axioms standard_endpoint
#print axioms capacity
#print axioms parameters
#print axioms short_endpoint
#print axioms short_capacity
end ReturnFocus.T12Capacity
