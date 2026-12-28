import P7Pack

/-!
Read and write physical sites through the very same size equality as
Locality.machine. All five phases are specialized to the address before
the state is read. The witness for a support list precedes the address.
-/
namespace ReturnFocus.P8Local
open ClockCycle Bridge Locality Wiring P7Local

variable {Γ : Type} {w b p k r : Nat}

private def toBit (sz : b = dim p k r) (i : Site p k r) : Fin b :=
  (encode i).cast sz.symm

private def readSites (sz : b = dim p k r) (x : State b) : Data p k r :=
  x ∘ toBit sz

private def liftPhase (sz : b = dim p k r) (F : Data p k r → Data p k r)
    (x : State b) (j : Fin b) : Bool :=
  F (readSites sz x) (decode p k r (j.cast sz))

private theorem read_lift (sz : b = dim p k r) (F : Data p k r → Data p k r)
    (x : State b) : readSites sz (liftPhase sz F x) = F (readSites sz x) := by
  subst b
  funext i
  simp only [readSites, toBit, liftPhase, Function.comp_apply, Fin.cast_refl, id_eq,
    decode_encode]

private theorem lift_dep (sz : b = dim p k r) (F : Data p k r → Data p k r)
    (j : Fin b) {l : List (Site p k r)}
    (h : Depends (fun x => F x (decode p k r (j.cast sz))) l) :
    Depends (fun x => liftPhase sz F x j) (l.map (toBit sz)) := by
  intro x y eq
  exact h (readSites sz x) (readSites sz y) fun i hi =>
    eq (toBit sz i) (List.mem_map.mpr ⟨i, hi, rfl⟩)

theorem split_of_data (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^w) → Γ) (β : Dye)
    (a b₁ c d e : Op → Data p k r → Data p k r)
    (he : ∀ g x, e g (d g (c g (b₁ g (a g x)))) = action t β g x)
    (hs : ∀ j : Site p k r, ∃ l : List (Site p k r), l.length ≤ 21 ∧ j ∈ l ∧ ∀ g,
      Depends (fun x => a g x j) l ∧ Depends (fun x => b₁ g x j) l ∧
      Depends (fun x => c g x j) l ∧ Depends (fun x => d g x j) l ∧
      Depends (fun x => e g x j) l) :
    ∃ A B C D E : Program w b, (∀ i x, E i (D i (C i (B i (A i x)))) =
      interp (program sz t opcode name) β i x) ∧
      (∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 21 ∧ j ∈ l ∧ ∀ i,
        Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l ∧ Depends (fun x => D i x j) l ∧
        Depends (fun x => E i x j) l) := by
  let phase := fun (F : Op → Data p k r → Data p k r) i => liftPhase sz (F (opcode (name i)))
  refine ⟨phase a, phase b₁, phase c, phase d, phase e, ?_, ?_⟩
  · intro i x
    funext j
    change e _ (readSites sz
      (liftPhase sz (d _) (liftPhase sz (c _) (liftPhase sz (b₁ _) (liftPhase sz (a _) x))))) _ = _
    rw [read_lift, read_lift, read_lift, read_lift, he]
    rfl
  · intro j
    obtain ⟨l, hl, hj, h⟩ := hs (decode p k r (j.cast sz))
    refine ⟨l.map (toBit sz), by rw [List.length_map]; exact hl,
      List.mem_map.mpr ⟨_, hj, ?_⟩, ?_⟩
    · unfold toBit
      rw [encode_decode]
      rfl
    · intro i
      let g := opcode (name i)
      obtain ⟨ha, hb, hc, hd, he'⟩ := h g
      exact ⟨lift_dep sz (a g) j ha, lift_dep sz (b₁ g) j hb, lift_dep sz (c g) j hc,
        lift_dep sz (d g) j hd, lift_dep sz (e g) j he'⟩

#check read_lift
#check lift_dep
#check split_of_data
#print axioms read_lift
#print axioms lift_dep
#print axioms split_of_data

end ReturnFocus.P8Local
