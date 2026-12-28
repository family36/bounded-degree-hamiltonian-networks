import P8Lift
import P8Inverse

/-!
U and V name destinations of old values. A forward phase reads from
the inverse destination and the corresponding return phase reads from
the destination itself. The center computes the old operation in the
original coordinates, using the original color and guard.
-/
namespace ReturnFocus.P8Local
open ClockCycle Bridge Locality Wiring P7Local P8Core

variable {Γ : Type} {w b p k r : Nat}

noncomputable def outwardRow (g : Op) (x : Data p k r) : Data p k r := x ∘ Ui g
noncomputable def outwardCol (g : Op) (x : Data p k r) : Data p k r := x ∘ Vi g
noncomputable def inwardCol (g : Op) (x : Data p k r) : Data p k r := x ∘ V g
noncomputable def inwardRow (g : Op) (x : Data p k r) : Data p k r := x ∘ U g

noncomputable def central (t : Taps p k) (β : Dye) (g : Op) (x : Data p k r) :
    Data p k r :=
  outwardCol g (outwardRow g (action t β g (inwardRow g (inwardCol g x))))

private theorem cancel (g : Op) (x : Data p k r) :
    inwardRow g (inwardCol g (outwardCol g (outwardRow g x))) = x := by
  funext i
  change x (Ji g (J g i)) = x i
  rw [Ji_J]

theorem product (t : Taps p k) (β : Dye) (g : Op) (x : Data p k r) :
    inwardRow g (inwardCol g (central t β g (outwardCol g (outwardRow g x)))) =
      action t β g x := by
  rw [central, cancel, cancel]

theorem support_five (t : Taps p k) (β : Dye) (i : Site p k r) (h : Good t i) :
    ∃ l : List (Site p k r), l.length ≤ 21 ∧ i ∈ l ∧ ∀ g,
      Depends (fun x => outwardRow g x i) l ∧ Depends (fun x => outwardCol g x i) l ∧
      Depends (fun x => central t β g x i) l ∧ Depends (fun x => inwardCol g x i) l ∧
      Depends (fun x => inwardRow g x i) l := by
  obtain ⟨l, hl, hi, hrow⟩ := h
  refine ⟨l, hl, hi, ?_⟩
  intro g
  obtain ⟨hu, hui, hv, hvi, hcenter⟩ := hrow g
  refine ⟨fun _ _ eq => eq _ hui, fun _ _ eq => eq _ hvi, ?_,
    fun _ _ eq => eq _ hv, fun _ _ eq => eq _ hu⟩
  intro x y eq
  exact hcenter β (x ∘ J g) (y ∘ J g) fun q hq => eq (J g q) hq

theorem split_of_rows (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^w) → Γ) (β : Dye) (h : ∀ i : Site p k r, Good t i) :
    ∃ A B C D E : Program w b, (∀ i x, E i (D i (C i (B i (A i x)))) =
      interp (program sz t opcode name) β i x) ∧
      (∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 21 ∧ j ∈ l ∧ ∀ i,
        Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l ∧ Depends (fun x => D i x j) l ∧
        Depends (fun x => E i x j) l) :=
  P8Local.split_of_data sz t opcode name β outwardRow outwardCol (central t β)
    inwardCol inwardRow (P8Local.product t β) (fun i => support_five t β i (h i))

#check cancel
#check product
#check support_five
#check split_of_rows
#print axioms cancel
#print axioms product
#print axioms support_five
#print axioms split_of_rows

end ReturnFocus.P8Local
