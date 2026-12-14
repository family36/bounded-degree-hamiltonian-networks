import Regions
import SeedVis

/- Unconditional composition.  In particular the bound on the four
   readers is a closed term, outside all dimension and offset binders. -/
namespace ReturnFocus.AllDimensions
open ClockCycle
open ReturnFocus Bridge
open scoped Classical

theorem leaves : Join.Leaves SeedVis.cost := by
  intro p r n hp hr _ hn
  exact SeedVis.vreadable (B:=WordScan.leafCost 25) hp hr hn

theorem read_seed : Pitch.Readers (Join.budget Regions.cost SeedVis.cost) :=
  Regions.all_of_leaves leaves

theorem all_states : ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  Pitch.bounded read_seed

theorem bounded : Target.Bounded := Target.bounded all_states

theorem weak_false : ¬Target.Weak := Target.not_weak bounded

theorem exact_cycle :
    ∃ d : Nat, 1 ≤ d ∧ ∀ n : Nat, 1 ≤ n →
      ∃ f : (Fin n → Bool) → (Fin n → Bool),
      (∀ x y, f x = f y → x = y) ∧
      (∀ y, ∃ x, f x = y) ∧
      (∀ x y, ∃ k : Nat, ClockCycle.run f k x = y) ∧
      (∀ x k, ClockCycle.run f k x = x ↔ 2^n ∣ k) ∧
      ∀ i : Fin n, ((List.finRange n).filter (fun j =>
        decide (∃ x : Fin n → Bool, f (fun u => if u = j then !(x u) else x u) i ≠ f x i))).length ≤ d :=
  Plain.exact_cycle all_states

theorem arbitrarily_small (q N : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ N ≤ n ∧
      ∃ f : State n → State n, Target.Hamiltonian f ∧
        ∀ i, q * Target.inDeg f i < n :=
  Plain.small_ratio bounded q N

#print axioms leaves
#print axioms read_seed
#check all_states
#print axioms all_states
#check bounded
#print axioms bounded
#check weak_false
#print axioms weak_false
#check exact_cycle
#print axioms exact_cycle
#print axioms arbitrarily_small
end ReturnFocus.AllDimensions
