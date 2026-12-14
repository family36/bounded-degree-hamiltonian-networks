import Field
import SeedIndex

/-! Common interface for the row decoder and the addressed shear job. -/
namespace ReturnFocus.ShearScan
open ClockCycle ScanKit BeforeAfter
variable {m n : Nat}

def opened : Mode m → Bool
  | .opened => true
  | .first _ => false

def limit : Mode m → Nat
  | .opened => m+1
  | .first c => c.val

def Easy (B : Nat) (j : State n → Mode m × Shear m) :=
  Cheap B (fun x => opened (j x).1) ∧
  Field B (fun x => limit (j x).1) ∧
  Field B (fun x => (j x).2.dst.val) ∧
  Field B (fun x => (j x).2.src.val) ∧
  Cheap B (fun x => (j x).2.sign)

theorem Easy.raise {B C : Nat} {j : State n → Mode m × Shear m}
    (hj : Easy B j) (h : B ≤ C) : Easy C j :=
  ⟨hj.1.raise h,hj.2.1.raise h,hj.2.2.1.raise h,hj.2.2.2.1.raise h,hj.2.2.2.2.raise h⟩

theorem limit_le (u : Mode m) : limit u ≤ m+1 := by
  cases u with
  | opened => exact Nat.le_refl _
  | first c => exact Nat.le_of_lt c.isLt

#print axioms Easy.raise
#print axioms limit_le
end ReturnFocus.ShearScan
