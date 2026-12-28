import D299Bridge
import D224Clock
import P8Local

/-!
The grouped mask gives a special action at every address named ring.
Its full cycle is lifted to eight phases using the very same name table.
-/
namespace ReturnFocus.D9Low
open ClockCycle Bridge Locality Assembler SeedLower BridgeSeed
open Wiring (Depends)
open scoped Classical

variable {n m p r w P H : Nat}

/-- The row list is chosen before the address and covers all five actions.
At a ring address we read the row itself for the four identity actions. -/
theorem split_ring (p r : Nat) (name : Fin (2^w) → Op) (β : Dye) :
    ∃ A B C D E : Program w (Route.n p r),
      (∀ i x, E i (D i (C i (B i (A i x)))) = machineAct p r β (name i) x) ∧
      (∀ j, ∃ l : List (Fin (Route.n p r)), l.length ≤ 21+20 ∧ j ∈ l ∧ ∀ i,
        Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l ∧ Depends (fun x => D i x j) l ∧
        Depends (fun x => E i x j) l) := by
  obtain ⟨A,B,C,D,E,eq,rows⟩ :=
    P8Local.split_program (Route.sz p r) (Hooks p) id name β
  let replace (f : State (Route.n p r) → State (Route.n p r))
      (X : Program w (Route.n p r)) : Program w (Route.n p r) :=
    fun i => if name i = .ring then f else X i
  refine ⟨replace id A, replace id B, replace (pulse p r) C,
    replace id D, replace id E, ?_, ?_⟩
  · intro i x
    by_cases hi : name i = .ring
    · simp only [replace, machineAct, ite_eq_left hi, id_eq]
    · simp only [replace, machineAct, ite_eq_right hi]
      exact eq i x
  · intro j
    obtain ⟨l,hl,hj,hs⟩ := rows j
    obtain ⟨u,hu,hp⟩ := pulse_degree p r j
    have mem : j ∈ l ++ u := List.mem_append.mpr (.inl hj)
    refine ⟨l ++ u, ?_, mem, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add hl hu
    intro i
    by_cases hi : name i = .ring
    · have hold : Depends (fun x => x j) (l ++ u) := fun _ _ h => h _ mem
      have center : Depends (fun x => pulse p r x j) (l ++ u) :=
        fun x y h => hp x y (fun k hk => h k (List.mem_append.mpr (.inr hk)))
      simp only [replace, ite_eq_left hi, id_eq]
      exact ⟨hold, hold, center, hold, hold⟩
    · have keep {f : State (Route.n p r) → Bool} (hf : Depends f l) :
          Depends f (l ++ u) :=
        fun x y h => hf x y (fun k hk => h k (List.mem_append.mpr (.inl hk)))
      obtain ⟨hA,hB,hC,hD,hE⟩ := hs i
      simp only [replace, ite_eq_right hi]
      exact ⟨keep hA, keep hB, keep hC, keep hD, keep hE⟩

/-- Both conclusions use the same five programs and the same eight-phase net. -/
theorem phases (l : List Op) (β : Dye)
    (hf : Full (net (interp (make w (machineAct p r) .nop l) β)) (2^(w+Route.n p r))) :
    Outcome (3+(w+Route.n p r)) (3+w+(21+20)) := by
  let src := make w (machineAct p r) .nop l
  obtain ⟨A,B,C,D,E,eq,rows⟩ := split_ring p r src.name β
  exact ⟨net (EightClock.eight A B C D E),
    EightClock.full (interp src β) A B C D E hf eq, EightClock.degree A B C D E rows⟩

/-- The grouped mask capacity is independent of the clock capacity. -/
theorem seed (cap : Fits P H w) (hp : 1 ≤ p) (hu : p ≤ P)
    (hr : r < 10*3^p) (hc : 64+r ≤ 16*3^p) :
    Target.Realizable (3+(w+(2*3^p+64+r))) (3+w+(21+20)) := by
  obtain ⟨h,hh,hh',_⟩ := SeedIndex.regular (64+r) (3^p-1)
  obtain ⟨h1,h2⟩ := fit cap hp hu hr hh' (grouped hc)
  let β : Dye := fun _ => false
  have hf := cycle (compatible hc) hh h1 h2 β
  obtain ⟨f,hf',hd⟩ := phases _ β hf
  rw [← Reduction.width_eq p r]
  exact D299.from_degree hf' hd

theorem interval (cap : Fits P H w) (hp : 1 ≤ p) (hu : p ≤ P)
    (lo : w+(2*3^p+64) ≤ m) (hi : m < w+(12*3^p+64))
    (mask : m ≤ w+(2*3^p+16*3^p)) :
    Target.Realizable (3+m) (3+w+(21+20)) := by
  let r := m-(w+(2*3^p+64))
  have he : m = w+(2*3^p+64+r) := by unfold r; omega
  rw [he]
  exact seed cap hp hu (by omega) (by omega)

/-- The new width starts at p = 5. All bounds here are for m = n - 3. -/
theorem bands (lo : 157 ≤ m) (hi : m < 4*3^7) : Target.Realizable (3+m) 144 := by
  rcases Nat.lt_or_ge m 193 with h3 | h3
  · exact D299.relax (interval (p:=2) fits4 (by decide) (by decide)
      lo (by omega) (by omega)) (by decide)
  rcases Nat.lt_or_ge m 301 with h4 | h4
  · exact D299.relax (interval (p:=3) fits4 (by decide) (by decide)
      h3 (by omega) (by omega)) (by decide)
  rcases Nat.lt_or_ge m 650 with h5 | h5
  · exact D299.relax (interval (p:=4) fits4 (by decide) (by decide)
      h4 (by omega) (by omega)) (by decide)
  rcases Nat.lt_or_ge m 1622 with h6 | h6
  · exact interval (p:=5) fits7 (by decide) (by decide) h5 (by omega) (by omega)
  exact interval (p:=6) fits7 (by decide) (by decide) h6 (by omega) (by omega)

/-- Addition through n = 159, then the grouped-mask construction through n = 8750. -/
theorem small (hi : n < 4*3^7+3) : Target.Realizable n 159 := by
  rcases Nat.lt_or_ge n 160 with h | h
  · exact D299.relax (D299.addition n) (by omega)
  have he : n = 3+(n-3) := by omega
  rw [he]
  exact D299.relax (bands (by omega) (by omega)) (by decide)

#check P8Local.split_program
#print axioms P8Local.split_program
#check BridgeSeed.pulse_degree
#print axioms BridgeSeed.pulse_degree
#check EightClock.full
#print axioms EightClock.full
#check EightClock.degree
#print axioms EightClock.degree
#check BridgeSeed.fits4
#print axioms BridgeSeed.fits4
#check BridgeSeed.fits7
#print axioms BridgeSeed.fits7
#check SeedIndex.regular
#print axioms SeedIndex.regular
#check BridgeSeed.fit
#print axioms BridgeSeed.fit
#check BridgeSeed.compatible
#print axioms BridgeSeed.compatible
#check BridgeSeed.cycle
#print axioms BridgeSeed.cycle
#check Reduction.width_eq
#print axioms Reduction.width_eq
#check D299.from_degree
#print axioms D299.from_degree
#check D299.addition
#print axioms D299.addition
#check D299.relax
#print axioms D299.relax
#check split_ring
#print axioms split_ring
#check phases
#print axioms phases
#check seed
#print axioms seed
#check interval
#print axioms interval
#check bands
#print axioms bands
#check small
#print axioms small

end ReturnFocus.D9Low
