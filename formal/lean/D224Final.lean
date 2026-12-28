import D224Ranges
import D224Clock
import P8Local

/- Reuse the original physical word at exactly n-3 dimensions on the
   standard and short bands. The eight-phase implementation is charged
   in both the state size and the one-step support. -/
namespace ReturnFocus.D224Final
open ClockCycle Locality Bridge
open D243 (PhysicalCycle)
open scoped Classical
variable {m n w : Nat}

def D : Nat := 224

theorem value : D = 224 := rfl
theorem strict : D < 300 := by decide
theorem improvement : D < 243 := by decide

theorem phases (h : PhysicalCycle m w) : Outcome (3+m) (3+w+21) := by
  obtain ⟨p,k,r,b,he,sz,u,name,β,hf⟩ := h
  rw [he]
  obtain ⟨A,B,C,D',E,eq,support⟩ := P8Local.split_program sz u id name β
  exact EightClock.transform (interp (program sz u id name) β) A B C D' E hf eq support

theorem split_bound (h : PhysicalCycle m w) : Target.Realizable (3+m) (3+w+21) := by
  obtain ⟨f,hf,hd⟩ := phases h
  exact D299.from_degree hf hd

theorem standard (lo : 8912 ≤ n) (hi : n < 4*3^20+3) : Target.Realizable n 224 := by
  obtain ⟨he,h⟩ := D224.reserve_standard lo hi
  rw [he]
  exact split_bound h

theorem short (lo : 4*3^20+3 ≤ n) (hi : n < 4*3^510) : Target.Realizable n 223 := by
  obtain ⟨he,h⟩ := D224.reserve_short lo hi
  rw [he]
  exact split_bound h

theorem realizable : ∀ n : Nat, 1 ≤ n → Target.Realizable n 224 := by
  intro n _
  rcases Nat.lt_or_ge n 8912 with h | h
  · exact D224.small h
  rcases Nat.lt_or_ge n (4*3^20+3) with u | u
  · exact standard h u
  rcases Nat.lt_or_ge n (4*3^510) with v | v
  · exact D299.relax (short u v) (by decide)
  · exact D299.relax (D224.upper v) (by decide)

theorem explicit_bound :
    ∃ d : Nat, d = 224 ∧ 1 ≤ d ∧ d < 300 ∧ ∀ n : Nat, 1 ≤ n → Target.Realizable n d :=
  ⟨D,value,by decide,strict,realizable⟩

/-- The same fixed update works for all states. In-degree counts all
    coordinates whose single-bit toggles can change the selected row. -/
theorem expanded :
    ∀ n : Nat, 1 ≤ n →
      ∃ f : (Fin n → Bool) → (Fin n → Bool),
        (((∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)) ∧
          ∃ x₀, ∀ y, ∃ k : Nat, ClockCycle.run f k x₀ = y) ∧
        ∀ i : Fin n,
          ((List.finRange n).filter (fun j => decide
            (∃ x : Fin n → Bool,
              f (fun u => if u = j then !(x u) else x u) i ≠ f x i))).length ≤ 224 :=
  realizable

#check D
#reduce D
#print axioms D

#check value
#check strict
#check improvement
#check phases
#check split_bound
#check standard
#check short
#check realizable
#check explicit_bound
#check expanded
#print axioms value
#print axioms strict
#print axioms improvement
#print axioms phases
#print axioms split_bound
#print axioms standard
#print axioms short
#print axioms realizable
#print axioms explicit_bound
#print axioms expanded
end ReturnFocus.D224Final
