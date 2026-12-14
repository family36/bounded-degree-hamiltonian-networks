import Join

/- Auxiliary projections, deliberately showing every quantifier.
   These are implications; see the final file for their instantiation. -/
namespace ReturnFocus.Plain
open ClockCycle
open ReturnFocus Bridge
open scoped Classical

theorem exact_cycle (h : ∃ d : Nat, ∀ n : Nat, Outcome n d) :
    ∃ d : Nat, 1 ≤ d ∧ ∀ n : Nat, 1 ≤ n →
      ∃ f : (Fin n → Bool) → (Fin n → Bool),
      (∀ x y, f x = f y → x = y) ∧
      (∀ y, ∃ x, f x = y) ∧
      (∀ x y, ∃ k : Nat, ClockCycle.run f k x = y) ∧
      (∀ x k, ClockCycle.run f k x = x ↔ 2^n ∣ k) ∧
      ∀ i : Fin n, ((List.finRange n).filter (fun j =>
        decide (∃ x : Fin n → Bool, f (fun u => if u = j then !(x u) else x u) i ≠ f x i))).length ≤ d := by
  obtain ⟨d,h⟩ := h
  refine ⟨d+1,Nat.succ_pos _,?_⟩
  intro n _
  obtain ⟨f,hf,hd⟩ := h n
  exact ⟨f,fun _ _ he => hf.bijective.1 he,hf.bijective.2,
    hf.reaches,hf.returns,fun i => Nat.le_succ_of_le (Target.essential hd i)⟩

theorem small_ratio (h : Target.Bounded) (q N : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ N ≤ n ∧
      ∃ f : State n → State n, Target.Hamiltonian f ∧
        ∀ i, q * Target.inDeg f i < n := by
  obtain ⟨d,_,h⟩ := h
  let n := q*d+N+1
  have hn : 1 ≤ n := Nat.succ_pos _
  obtain ⟨f,hf,hd⟩ := h n hn
  refine ⟨n,hn,by unfold n; omega,f,hf,?_⟩
  intro i
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (hd i)) (by unfold n; omega)

#print axioms exact_cycle
#print axioms small_ratio
end ReturnFocus.Plain
