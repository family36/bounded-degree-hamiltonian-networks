import AllDimensions

/- Numerical constants for the four-region construction and a
   capacity estimate for the schedule in FinalClock. -/
namespace HamiltonianAudit
open ReturnFocus

def K := Pitch.K (Join.budget Regions.cost SeedVis.cost)
def D := Synthesis.charge K

set_option maxHeartbeats 2500000 in
theorem cost : K = 30041771673964300329479 ∧
    D = 1805016090621207599149546989987682544513481920 := by
  decide +kernel

theorem room (a : Nat) (ha : 110 ≤ a) :
    D * (2*a+1)^2 ≤ 2*3^(a-5) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h0 : a+1 = 110
    · rw [h0,cost.2]; decide
    specialize ih (by omega)
    have hb : (2*(a+1)+1)^2 ≤ 3*(2*a+1)^2 := by
      have h : 2*(a+1)+1 ≤ 3*a := by omega
      have h' : 2*a ≤ 2*a+1 := by omega
      have h1 := Nat.pow_le_pow_left h 2
      have h2 := Nat.pow_le_pow_left h' 2
      rw [Nat.mul_pow] at h1 h2
      omega
    have hm := Nat.mul_le_mul_left D hb
    rw [Nat.mul_left_comm D 3] at hm
    rw [show a+1-5 = a-5+1 by omega, Nat.pow_succ 3, ← Nat.mul_assoc 2]
    omega

theorem terminal : 2*3^109 + 24*842939 < 10^53 := by decide

#print axioms AllDimensions.exact_cycle
#print axioms cost
#print axioms room
#print axioms terminal
end HamiltonianAudit
