import U11PartitionShape
import U11Cert
import U11Short
import D300PartitionIndex

namespace ReturnFocus.U11Part
open Locality (Op)
open Formula (Bits)
open U11Formula (Raw Reads)
open D300Word
open ShearScan (iOf zOf sOf qOf pathOf)
open GuardScan (Perm applyPerm path)
open SeedIndex (width)
open PaddedLeaf (leafWidth)
open ShearIndex (jobWidth)
open D300 (scanWidth Root)
variable {n p r a t T h : Nat}

export D300Part (power_bound width_fit depth_fit poly)

theorem root_digits (ha : Root p a t T) :
    T ≤ 6+U11Formula.g t ∧ 2*T ≤ 6+U11Formula.g t ∧ U11Formula.g t+3 ≤ 6+U11Formula.g t ∧ scanWidth p ≤ Hierarchy.s a := by
  have hT := U11Digits.two_long ha
  have hp := ha.size
  have hlow := ha.lower

  unfold scanWidth
  omega

export D300Part (asFin asFin_eq command fan_command back_command cut_command ok
  command_idle destWrap srcWrap shiftBy modulo_eq cut_values jobExp job_pow row_pow)

theorem gate_raw {y : Bits n → Nat} (hy : Raw y) (p : Nat) :
    Raw (fun x => iOf p (y x)) ∧ Raw (fun x => zOf p (y x)) :=
  ⟨(hy.div (AlignedRoute.d p)).mod 12,hy.mod _⟩

theorem route_raw {y : Bits n → Nat} (hy : Raw y) (p h : Nat) :
    Raw (fun x => route p h (y x)) ∧ Raw (fun x => index p h (y x)) := by
  simp only [route,index,SeedV.width_two,SeedIndex.width_two]
  exact ⟨(hy.div _).mod _,(hy.div _).div _⟩

export D300Part (pred_bound)

#check cut_values
#check command_idle
#print axioms power_bound
#print axioms width_fit
#print axioms depth_fit
#print axioms poly
#print axioms root_digits
#print axioms fan_command
#print axioms back_command
#print axioms cut_command
#print axioms command_idle
#print axioms modulo_eq
#print axioms cut_values
#print axioms gate_raw
#print axioms route_raw
#print axioms pred_bound
end ReturnFocus.U11Part
