import Locality

/-!
The old machine reads a slot by encoding its physical site and undoing
the size equality. The same readout lifts the three data actions and a
single list of sites per output to binary coordinates.
-/

namespace ReturnFocus.P7Local
open ClockCycle Bridge Locality Wiring

variable {Γ : Type} {w b p k r : Nat}

abbrev Data (p k r : Nat) := Site p k r → Bool

noncomputable def action (t : Taps p k) (β : Dye) (g : Op)
    (x : Data p k r) (i : Site p k r) : Bool :=
  (physicalRow t β i g).run (x ∘ source t i)

private def wire (sz : b = dim p k r) (i : Site p k r) : Fin b :=
  (encode i).cast sz.symm

private def read (sz : b = dim p k r) (x : State b) : Data p k r :=
  x ∘ wire sz

private def lift (sz : b = dim p k r) (A : Data p k r → Data p k r)
    (x : State b) (j : Fin b) : Bool :=
  A (read sz x) (decode p k r (j.cast sz))

private theorem read_lift (sz : b = dim p k r) (A : Data p k r → Data p k r)
    (x : State b) : read sz (lift sz A x) = A (read sz x) := by
  subst b
  funext i
  simp only [read, wire, lift, Function.comp_apply, Fin.cast_refl, id_eq, decode_encode]

private theorem lift_dep (sz : b = dim p k r) (A : Data p k r → Data p k r)
    (j : Fin b) {l : List (Site p k r)}
    (h : Depends (fun x => A x (decode p k r (j.cast sz))) l) :
    Depends (fun x => lift sz A x j) (l.map (wire sz)) := by
  intro x y he
  exact h (read sz x) (read sz y) fun i hi =>
    he (wire sz i) (List.mem_map.mpr ⟨i, hi, rfl⟩)

/-- Transfer a common data support to the *same* physical program,
    with any assignment of names and any proof of the size identity. -/
theorem split_of_data (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^w) → Γ) (β : Dye)
    (U V W : Op → Data p k r → Data p k r)
    (he : ∀ g x, W g (V g (U g x)) = action t β g x)
    (hs : ∀ j : Site p k r, ∃ l : List (Site p k r), l.length ≤ 41 ∧ j ∈ l ∧ ∀ g,
      Depends (fun x => U g x j) l ∧ Depends (fun x => V g x j) l ∧
        Depends (fun x => W g x j) l) :
    ∃ A B C : Program w b, (∀ i x, C i (B i (A i x)) =
      interp (program sz t opcode name) β i x) ∧
      (∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 41 ∧ j ∈ l ∧ ∀ i,
        Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
          Depends (fun x => C i x j) l) := by
  let phase := fun (D : Op → Data p k r → Data p k r) i => lift sz (D (opcode (name i)))
  refine ⟨phase U, phase V, phase W, ?_, ?_⟩
  · intro i x
    funext j
    change W _ (read sz (lift sz (V _) (lift sz (U _) x))) _ = _
    rw [read_lift, read_lift, he]
    rfl
  · intro j
    obtain ⟨l, hl, hj, h⟩ := hs (decode p k r (j.cast sz))
    refine ⟨l.map (wire sz), by rw [List.length_map]; exact hl,
      List.mem_map.mpr ⟨_, hj, ?_⟩, ?_⟩
    · unfold wire
      rw [encode_decode]
      rfl
    · intro i
      let g := opcode (name i)
      exact ⟨lift_dep sz (U g) j (h g).1, lift_dep sz (V g) j (h g).2.1,
        lift_dep sz (W g) j (h g).2.2⟩

/-- Absent terminals select idle and use only the original output bit. -/
theorem gate_eq (t : Taps p k) (i : Site p k r) (u a b : Pin)
    (f : Bool → Bool → Bool → Bool) (x y : Data p k r)
    (hi : x i = y i) (ha : x (source t i (.pin a)) = y (source t i (.pin a)))
    (hb : x (source t i (.pin b)) = y (source t i (.pin b))) :
    (gate i u a b f).run (x ∘ source t i) = (gate i u a b f).run (y ∘ source t i) := by
  unfold gate
  split
  · change f (x i) _ _ = f (y i) _ _
    simp only [Function.comp_apply, hi, ha, hb]
  · exact hi

/-- Changing the input state never changes the reserved destination.
    In particular a conjugated update retains the original h here. -/
theorem portEdge_eq (t : Taps p k) (β : Dye) (i : Site p k r)
    (h : Port) (x y : Data p k r) (hi : x i = y i)
    (hh : x (.y h) = y (.y h)) :
    action t β (.portEdge h) x i = action t β (.portEdge h) y i := by
  cases i with
  | cell a b =>
    cases b
    · simp only [action, physicalRow]
      split
      · change (x (.cell a false) ^^ x (.y h)) = (y (.cell a false) ^^ y (.y h))
        rw [hi, hh]
      · exact hi
    · exact hi
  | _ => exact hi

#check split_of_data
#print axioms split_of_data
#print axioms gate_eq
#print axioms portEdge_eq

end ReturnFocus.P7Local
