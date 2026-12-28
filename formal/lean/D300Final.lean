import D300Combined
import D300CertFormula
import D300Partition
import D300Pin

/- The six-section word and its tests refer to the same reader
   at every address. The first all-dimensions proof uses the resulting
   seed at all large scales. The second uses the hybrid upper range. -/
namespace ReturnFocus.D300Final
open Hierarchy (s)
open scoped Classical

theorem reader : D300Cert.ReaderLaw := by
  intro p r a t T root hr
  exact D300Part.partition root hr (D300Pin.gates23 root hr)

theorem cover {p r a t T : Nat} (root : D300.Root p a t T) (hr : r < 10*3^p) :
    D300.FormulaCover D300Formula.D t (D300Word.seed root.size hr (s a)) :=
  D300Cert.reader_cover root.size hr (reader p r a t T root hr)

theorem formula : D300.FormulaLaw D300Formula.D :=
  D300Cert.formula_law reader

theorem seed : D300.SeedLaw :=
  D300.of_compiler D300.physical_compiler formula

/-- Every positive dimension, with no upper cutoff on the six-section reader. -/
theorem realizable : ∀ n : Nat, 1 ≤ n → Target.Realizable n 300 :=
  D300.all_dimensions D300.middle_closed seed

/-- Alternate assembly using the hybrid construction above its cutoff. -/
theorem via_combined : ∀ n : Nat, 1 ≤ n → Target.Realizable n 300 :=
  D300.combined (fun _ _ _ _ _ root _ hr _ => cover root hr)

/-- A single bijection of the Boolean cube has an orbit covering all states.
    For each output at most 300 inputs can change its value under a single
    flip, including the input with the same index. -/
theorem expanded :
    ∀ n : Nat, 1 ≤ n →
      ∃ f : (Fin n → Bool) → (Fin n → Bool),
        (((∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)) ∧
          ∃ x₀, ∀ y, ∃ k : Nat, ClockCycle.run f k x₀ = y) ∧
        ∀ i : Fin n,
          ((List.finRange n).filter (fun j => decide
            (∃ x : Fin n → Bool,
              f (fun u => if u = j then !(x u) else x u) i ≠ f x i))).length ≤ 300 :=
  realizable

#check reader
#check cover
#check formula
#check seed
#check realizable
#check via_combined
#check expanded
#print axioms reader
#print axioms cover
#print axioms formula
#print axioms seed
#print axioms realizable
#print axioms via_combined
#print axioms expanded
end ReturnFocus.D300Final

