import DWordBranches
import D299Capacity

/- Capacity of the short branch, with the old clock s a and a new clock V. -/
namespace ReturnFocus.DWordCap
open Hierarchy (s)
open D300
variable {p a t T n : Nat}

/-- Length allowance for one test at depth 19 + 4*t. -/
def Q (a t : Nat) : Nat := 224 * (4 * s a + 1) * 4^(19 + 4*t)

def V : Nat := 186

theorem charges (ha : a ≤ 9) (ht : t ≤ 10) :
    Q a t ≤ Q 9 10 ∧ gates a ≤ gates 9 ∧ headCost a ≤ headCost 9 ∧ incCost a ≤ incCost 9 := by
  have hs : s a ≤ s 9 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ha)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 224 (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)) _
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

/-- All six sectors and both fixed costs, including the initial ring. -/
theorem endpoint :
    2^185 < stageCost 9 (B * 2 * (Q 9 10 + gates 9)) ∧
      stageCost 9 (B * 2 * (Q 9 10 + gates 9)) ≤ 2^V := by
  unfold stageCost B Q headCost incCost gates s V
  decide

/-- This pair of parameters actually occurs at the top of the short range. -/
theorem tail (h : Root p a t T) (hl : 411 ≤ p) (hp : p < 510) :
    a = 9 ∧ t = 10 := by
  obtain ⟨ha,ht⟩ := D299.short_parameters h hp
  have hs := h.lower
  have ht' := h.short.1
  unfold s at hs
  unfold scanWidth at ht'
  constructor
  · by_cases h8 : a ≤ 8
    · have := Nat.pow_le_pow_right (by decide : 0 < 3) h8
      omega
    omega
  · by_cases h9 : t ≤ 9
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h9
      omega
    omega

/-- The last two bounds discharge the clock comparison and the premise
    of fill20 before any choice of the remainder. -/
theorem short_capacity (h : Root p a t T) (hp : p < 510) :
    stageCost a (B * 2 * (Q a t + gates a)) ≤ 2^V ∧
      V < s a ∧ V + s a < 192*p := by
  obtain ⟨ha,ht⟩ := D299.short_parameters h hp
  obtain ⟨hq,hg,hh,hi⟩ := charges ha ht
  have hb := Nat.mul_le_mul_left (B * 2) (Nat.add_le_add hq hg)
  have hcost := Nat.add_le_add (Nat.add_le_add hh hb) hi
  refine ⟨Nat.le_trans hcost endpoint.2, ?_⟩
  have hl := h.lower
  have hu := h.upper
  have hs := h.size
  unfold V
  omega

/-- In the form needed by assemble_stage, n is the filtered list length. -/
theorem fits (hn : n ≤ B)
    (hc : stageCost a (B * 2 * (Q a t + gates a)) ≤ 2^V) :
    stageCost a (n * (2 * (Q a t + gates a))) ≤ 2^V := by
  rw [Nat.mul_assoc B] at hc
  have hm := Nat.mul_le_mul_right (2 * (Q a t + gates a)) hn
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hm _) _) hc

#check Q
#print axioms Q
#check V
#print axioms V
#check D299.short_parameters
#print axioms D299.short_parameters
#check charges
#print axioms charges
#check endpoint
#print axioms endpoint
#check tail
#print axioms tail
#check short_capacity
#print axioms short_capacity
#check fits
#print axioms fits
end ReturnFocus.DWordCap
