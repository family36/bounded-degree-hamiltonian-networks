import P7Pack
import P7Route
import P7Mask

/-!
The first and third phases move values within a bank. The central
phase reads the inverse image of the original row and keeps the physical
letter, tap assignment and colors fixed. The same list also contains the
output itself for the fourth phase.
-/
namespace ReturnFocus.P7Local
open ClockCycle Bridge Locality Wiring P7Route

variable {Γ : Type} {w b p k r : Nat}

private def extra : List Slot :=
  [.own] ++ (List.finRange 5).map Slot.route ++
    (List.finRange 6).map Slot.triple ++ (List.finRange 4).map Slot.pair ++
    (List.finRange 16).map Slot.mask

private theorem extra_length : extra.length = 32 := by
  simp only [extra, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]

private def block (t : Taps p k) (i : Site p k r) : List (Site p k r) :=
  match i with
  | .y h => (bank h).map Site.y
  | _ => extra.map (source t i)

def support (t : Taps p k) (i : Site p k r) : List (Site p k r) :=
  [source t i (.pin .lo), source t i (.pin .hi), source t i (.pin .head)] ++
    front.map Site.y ++ block t i

theorem length_support (t : Taps p k) (i : Site p k r) :
    (support t i).length = 41 := by
  have hb : (block t i).length = 32 := by
    cases i <;> simp only [block, List.length_map, length_bank, extra_length]
  simp only [support, List.length_append, List.length_cons, List.length_nil,
    List.length_map, length_front, hb]

private theorem in_block (t : Taps p k) (i : Site p k r) {a : Site p k r}
    (ha : a ∈ block t i) : a ∈ support t i := List.mem_append.mpr (.inr ha)

private theorem bank_mem (t : Taps p k) (u : Port) {v : Port}
    (hv : v ∈ bank u) : Site.y v ∈ support (r := r) t (.y u) :=
  in_block _ _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

/-- On Y outputs all these old sources reduce to the output itself. -/
private theorem extra_mem (t : Taps p k) (i : Site p k r) (s : Slot) (hs : s ∈ extra) :
    source t i s ∈ support t i := by
  cases i with
  | y u =>
    cases s with
    | pin v => simp [extra] at hs
    | _ => exact bank_mem t u (self_bank u)
  | _ => exact in_block _ _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

theorem own_mem (t : Taps p k) (i : Site p k r) : i ∈ support t i :=
  extra_mem t i .own (by simp [extra])

theorem pull_mem (t : Taps p k) (g : Op) (i : Site p k r) :
    pull g i ∈ support t i := by
  cases i with
  | y u => exact bank_mem t u (back_bank g u)
  | _ => exact own_mem t _

theorem push_mem (t : Taps p k) (g : Op) (i : Site p k r) :
    push g i ∈ support t i := by
  cases i with
  | y u => exact bank_mem t u (send_bank g u)
  | _ => exact own_mem t _

/-- Relocated operands can use either bank's three front positions.
When a head is missing its fallback is the original row, then restored. -/
private theorem pin_mem (t : Taps p k) (g : Op) (i : Site p k r) (a : Pin)
    (ha : a ∈ wants g) :
    push g (source t (pull g i) (.pin a)) ∈ support t i := by
  apply List.mem_append.mpr
  left
  cases a with
  | y u =>
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, send_front ha, rfl⟩))
  | lo => exact List.mem_append.mpr (.inl (List.mem_cons.mpr (.inl rfl)))
  | hi => exact List.mem_append.mpr (.inl (List.mem_cons.mpr
      (.inr (List.mem_cons.mpr (.inl rfl)))))
  | head =>
    have eq : push g (source t (pull g i) (.pin .head)) = source t i (.pin .head) := by
      simp only [source, terminal]
      split
      · rfl
      · exact push_pull g i
    rw [eq]
    simp


def transfer (g : Op) (x : Data p k r) : Data p k r := x ∘ pull g

def restore (g : Op) (x : Data p k r) : Data p k r := x ∘ push g

noncomputable def middle (t : Taps p k) (β : Dye) (g : Op) (x : Data p k r) :
    Data p k r := transfer g (action t β g (restore g x))

private theorem restore_transfer (g : Op) (x : Data p k r) :
    restore g (transfer g x) = x := by
  funext i
  simp only [restore, transfer, Function.comp_apply, pull_push]

theorem product (t : Taps p k) (β : Dye) (g : Op) (x : Data p k r) :
    restore g (middle t β g (transfer g x)) = action t β g x := by
  rw [middle, restore_transfer, restore_transfer]

theorem middle_dep (t : Taps p k) (β : Dye) (g : Op) (i : Site p k r) :
    Depends (fun x => middle t β g x i) (support t i) := by
  intro x y h
  have hi : restore g x (pull g i) = restore g y (pull g i) := by
    simp only [restore, Function.comp_apply, push_pull]
    exact h _ (own_mem t i)
  have hp (a : Pin) (ha : a ∈ wants g) :
      restore g x (source t (pull g i) (.pin a)) =
        restore g y (source t (pull g i) (.pin a)) :=
    h _ (pin_mem t g i a ha)
  change action t β g (restore g x) (pull g i) = action t β g (restore g y) (pull g i)
  cases g with
  | nop => exact hi
  | flip u =>
    have hu := hp u (by simp [wants])
    exact gate_eq t _ u u u (fun b _ _ => !b) _ _ hi hu hu
  | cnot a u =>
    have ha := hp a (by simp [wants])
    exact gate_eq t _ u a a (fun b c _ => b ^^ c) _ _ hi ha ha
  | toffoli a b u =>
    exact gate_eq t _ u a b (fun z c d => z ^^ (c && d)) _ _ hi
      (hp a (by simp [wants])) (hp b (by simp [wants]))
  | swap a b =>
    simp only [action, physicalRow]
    split
    · have hb := hp b (by simp [wants])
      exact gate_eq t _ a b b (fun _ v _ => v) _ _ hi hb hb
    · have ha := hp a (by simp [wants])
      exact gate_eq t _ b a a (fun _ v _ => v) _ _ hi ha ha
  | portEdge u =>
    exact portEdge_eq t β _ u _ _ hi (hp (.y u) (by simp [wants]))
  | heavy c op =>
    apply P7Mask.heavy_eq t β (pull (.heavy c op) i) c op
      (restore (.heavy c op) x) (restore (.heavy c op) y) _ hi
    · intro j
      cases i with
      | y _ => exact hi
      | _ => exact h _ (extra_mem _ _ (.route j) (by simp [extra]))
    · intro j
      cases i with
      | y _ => exact hi
      | _ => exact h _ (extra_mem _ _ (.triple j) (by simp [extra]))
    · intro j u hu
      change x (.tape u) = y (.tape u)
      apply h
      rw [← hu]
      cases i with
      | y _ => contradiction
      | _ => exact extra_mem _ _ (.mask j) (by simp [extra])
    · intro u hu
      exact hp (.y u) (by simp [wants, hu])
  | ring =>
    have hr (z : Data p k r) : restore .ring z = z :=
      funext fun a => congrArg z (push_ring a)
    rw [hr x, hr y, pull_ring]
    exact P7Mask.ring_eq t β i x y (h _ (own_mem t i))
      (fun j => h _ (extra_mem t i (.pair j) (by simp [extra])))
      (fun j => h _ (extra_mem t i (.mask j) (by simp [extra])))

theorem split_program (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^w) → Γ) (β : Dye) :
    ∃ A B C : Program w b, (∀ i x, C i (B i (A i x)) =
      interp (program sz t opcode name) β i x) ∧
      (∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 41 ∧ j ∈ l ∧ ∀ i,
        Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
          Depends (fun x => C i x j) l) := by
  apply split_of_data sz t opcode name β transfer (middle t β) restore (product t β)
  intro i
  refine ⟨support t i, Nat.le_of_eq (length_support t i), own_mem t i, ?_⟩
  intro g
  exact ⟨fun _ _ h => h _ (pull_mem t g i), middle_dep t β g i,
    fun _ _ h => h _ (push_mem t g i)⟩

#check split_program
#print axioms product
#print axioms middle_dep
#print axioms split_program
#check length_support
#print axioms length_support
#print axioms pin_mem
end ReturnFocus.P7Local
