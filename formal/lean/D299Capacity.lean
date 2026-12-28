import D300Capacity

/- Short branch. Bound the cost before replacing it by a power with
   exponent 105+T+8*t. The long branch is unchanged. -/
namespace ReturnFocus.D299
open Hierarchy (s)
open D300
variable {p a t T b u : Nat}

theorem short_parameters (h : Root p a t T) (hp : p < 510) :
    a ≤ 9 ∧ t ≤ 10 := by
  refine ⟨?_,h.short.2 10 (by unfold scanWidth; omega)⟩
  apply Classical.byContradiction
  intro hu
  have large : 3^10 ≤ 3^a := Nat.pow_le_pow_right (by decide) (by omega)
  have upper := h.upper
  unfold s at upper
  omega

theorem initial_mono (ha : a ≤ b) (ht : t ≤ u) :
    initialCost a t ≤ initialCost b u := by
  have hs : s a ≤ s b :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ha)
  have hq : query a t ≤ query b u :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 336 (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hg : gates a ≤ gates b :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  have hh : headCost a ≤ headCost b :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)) _
  have hi : incCost a ≤ incCost b :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  exact Nat.add_le_add (Nat.add_le_add hh
    (Nat.mul_le_mul_left _ (Nat.add_le_add hq hg))) hi

theorem endpoint_cost : 2^198 < initialCost 9 10 ∧ initialCost 9 10 ≤ 2^199 := by
  unfold initialCost stageCost headCost query gates incCost s
  decide

theorem short_capacity (h : Root p a t T) (hp : p < 510) :
    initialCost a t ≤ 2^199 ∧ 199 < s a := by
  obtain ⟨ha,ht⟩ := short_parameters h hp
  have hl := h.lower
  have hm := h.size
  exact ⟨Nat.le_trans (initial_mono ha ht) endpoint_cost.2,by omega⟩

/-- Endpoints of the small bridge, the two short-clock widths around
    p=410, and the earliest legal width-486 table step. -/
theorem boundaries :
    12*3^19 = 4*3^20 ∧ s 5 < 32*20 ∧ 32*20 ≤ s 6 ∧
    s 7 < 32*410 ∧ 32*410 ≤ s 8 ∧ s 8 < 32*411 ∧ 32*411 ≤ s 9 ∧
    s 9 = 39366 ∧ 32*509 ≤ s 9 ∧ 32*510 ≤ s 9 ∧
    2^9 < scanWidth 411 ∧ scanWidth 509 ≤ 2^10 ∧
    509 < s 5+23+1 ∧ s 5+23+1 = 510 := by
  unfold s scanWidth
  decide

#check short_parameters
#check initial_mono
#check endpoint_cost
#check short_capacity
#check boundaries
#print axioms short_parameters
#print axioms initial_mono
#print axioms endpoint_cost
#print axioms short_capacity
#print axioms boundaries
end ReturnFocus.D299
