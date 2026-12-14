import Pitch

/- Boolean problem A/B in core Lean. Unlike a syntactic support bound,
   the numerical degree here counts only inputs whose single-bit
   complements actually change a given output, including itself. -/
namespace ReturnFocus.Target
open ClockCycle
open ReturnFocus Bridge
open scoped Classical
variable {n d : Nat} {f : State n → State n}

def DependsOn (f : State n → State n) (i j : Fin n) :=
  ∃ x, f (Dispatch.toggle j x) i ≠ f x i

noncomputable def inDeg (f : State n → State n) (i : Fin n) :=
  ((List.finRange n).filter (fun j => decide (DependsOn f i j))).length

def Hamiltonian (f : State n → State n) :=
  Bijective f ∧ ∃ x₀ : State n, ∀ y, ∃ k, ClockCycle.run f k x₀ = y

def Realizable (n d : Nat) :=
  ∃ f : State n → State n, Hamiltonian f ∧ ∀ i, inDeg f i ≤ d

def Bounded := ∃ d, 1 ≤ d ∧ ∀ n, 1 ≤ n → Realizable n d
def Weak := ∀ d, 1 ≤ d → ∃ N, ∀ n, N ≤ n → 1 ≤ n → ¬Realizable n d

theorem count {α : Type} [DecidableEq α] (u v : List α) (h : u.Nodup)
    (inc : ∀ a ∈ u, a ∈ v) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp h
    have hva := inc a List.mem_cons_self
    have hinc : ∀ b ∈ u, b ∈ v.erase a := by
      intro b hb
      have hne : b ≠ a := fun he => ha (he ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (inc b (List.mem_cons_of_mem _ hb))
    have hl := ih (v.erase a) hu hinc
    rw [List.length_erase_of_mem hva] at hl
    have hv : 0 < v.length := List.length_pos_of_mem hva
    rw [List.length_cons]
    omega

theorem essential (h : Degree f d) : ∀ i, inDeg f i ≤ d := by
  intro i
  obtain ⟨l,hl,hd⟩ := h i
  refine Nat.le_trans (count _ l ((List.nodup_finRange n).filter _) ?_) hl
  intro j hj
  obtain ⟨x,hx⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
  apply Classical.byContradiction
  intro hn
  apply hx
  exact hd _ _ (fun u hu => ite_eq_right (show u ≠ j from fun he => hn (he ▸ hu)))

theorem outcome (h : Outcome n d) : Realizable n (d+1) := by
  obtain ⟨f,hf,hdeg⟩ := h
  exact ⟨f,⟨hf.bijective,(fun _ => false),hf.reaches _⟩,fun i => Nat.le_trans (essential hdeg i) (Nat.le_succ _)⟩

theorem bounded (h : ∃ d : Nat, ∀ n : Nat, Outcome n d) : Bounded := by
  obtain ⟨d,h⟩ := h
  exact ⟨d+1,Nat.succ_pos _,fun n _ => outcome (h n)⟩

theorem not_weak (h : Bounded) : ¬ Weak := by
  obtain ⟨d,hd,hh⟩ := h
  intro h'
  obtain ⟨N,hN⟩ := h' d hd
  exact hN (N+1) (Nat.le_succ _) (Nat.succ_pos _) (hh _ (Nat.succ_pos N))

theorem consequences {B : Nat} (h : Pitch.Readers B) : Bounded ∧ ¬Weak := by
  have hb := bounded (Pitch.bounded h)
  exact ⟨hb,not_weak hb⟩

#print axioms essential
#print axioms bounded
#print axioms not_weak
#check consequences
#print axioms consequences
end ReturnFocus.Target
