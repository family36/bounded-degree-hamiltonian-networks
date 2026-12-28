import P8Pack
import P8Dense
import P8Light
import P8Tape
import P8Port

/-!
Every physical output has one list for all opcodes. The cell case
uses the same Active predicate that defines the physical exchange.
-/
namespace ReturnFocus.P8Local
open ClockCycle Bridge Locality Wiring P8Core

variable {Γ : Type} {w b p k r : Nat}

theorem all_rows (t : Taps p k) (i : Site p k r) : Good t i := by
  cases i with
  | y h => exact P8Port.good t h
  | tape j => exact P8Tape.good t j
  | cell a high =>
    by_cases h : P8Swap.Active r a
    · exact P8Dense.good t a high h
    · exact P8Light.good t a high h

theorem split_program (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^w) → Γ) (β : Dye) :
    ∃ A B C D E : Program w b, (∀ i x, E i (D i (C i (B i (A i x)))) =
      interp (program sz t opcode name) β i x) ∧
      (∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 21 ∧ j ∈ l ∧ ∀ i,
        Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l ∧ Depends (fun x => D i x j) l ∧
        Depends (fun x => E i x j) l) :=
  split_of_rows sz t opcode name β (all_rows t)

#check all_rows
#check split_program
#print axioms all_rows
#print axioms split_program

end ReturnFocus.P8Local
