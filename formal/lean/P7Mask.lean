import Locality

/-!
Row equalities for the old physical opcode in the middle of a conjugation.
The states may already have been pulled back along a port permutation.
The assumptions identify exactly which port values must survive that step.
-/
namespace ReturnFocus.P7Mask
open ClockCycle Bridge Locality

variable {p k r : Nat}

/-- Bulk reads tape data only. A reserved edge contributes false even if
its actual (port) source changed, and missing suffix entries contribute true. -/
theorem bulk_eq (e : Edge k r) (x y : Site p k r → Bool)
    (hm : ∀ j u, e.source p j = .tape u → x (.tape u) = y (.tape u)) :
    e.bulk (x ∘ e.source p) = e.bulk (y ∘ e.source p) := by
  cases e with
  | one => rfl
  | reserved _ => rfl
  | clock i =>
    exact congrArg Bool.not (hm 0 (i.castAdd r) rfl)
  | extra vs =>
    have entries :
        (fun j => (vs j).isNone || x ((Edge.extra vs : Edge k r).source p j)) =
        (fun j => (vs j).isNone || y ((Edge.extra vs : Edge k r).source p j)) := by
      funext j
      cases hj : vs j with
      | none => rfl
      | some v =>
        have hs : (Edge.extra vs : Edge k r).source p j = .tape (v.natAdd k) := by
          simp only [Edge.source, hj]
        exact hs ▸ hm j (v.natAdd k) hs
    exact congrArg (fun f => (List.finRange 16).all f) entries

/-- An absent guard does not require agreement on the default port. -/
theorem guarded_eq (i : Site p k r) (g : Option Port) (x y : Site p k r → Bool)
    (hg : ∀ h, g = some h → x (.y h) = y (.y h)) (hi : x i = y i)
    {u v : Bool} (hu : u = v) :
    guarded g (x i) (x (.y (g.getD 0))) u =
      guarded g (y i) (y (.y (g.getD 0))) v := by
  cases g with
  | none => exact hu
  | some h => simp only [guarded, Option.getD_some, hg h rfl, hi, hu]

/-- All heavy rows, including color-dependent exchanges and ROM data.
The only required Y agreement is for an actual guard. -/
theorem heavy_eq (t : Taps p k) (β : Dye) (i : Site p k r) (g : Option Port)
    (op : Heavy) (x y : Site p k r → Bool)
    (hg : ∀ h, g = some h → x (.y h) = y (.y h))
    (hi : x i = y i)
    (hr : ∀ j, x (source t i (.route j)) = y (source t i (.route j)))
    (ht : ∀ j, x (source t i (.triple j)) = y (source t i (.triple j)))
    (hm : ∀ j u, source t i (.mask j) = .tape u → x (.tape u) = y (.tape u)) :
    (heavyRow t β g i op).run (x ∘ source t i) =
      (heavyRow t β g i op).run (y ∘ source t i) := by
  have hmove (j : Fin 5) :
      (move g j).run (x ∘ source t i) = (move g j).run (y ∘ source t i) :=
    guarded_eq i g x y hg hi (hr j)
  have htriple (f : State 6 → Bool) :
      guarded g (x i) (x (.y (g.getD 0))) (f ((x ∘ source t i) ∘ Slot.triple)) =
      guarded g (y i) (y (.y (g.getD 0))) (f ((y ∘ source t i) ∘ Slot.triple)) :=
    guarded_eq i g x y hg hi (congrArg f (funext ht))
  cases i with
  | y _ => cases op <;> exact hi
  | tape _ =>
    cases op with
    | tapeMirror s => exact hmove (if s then 1 else 0)
    | _ => exact hi
  | cell a high =>
    cases op with
    | ringMirror s => exact hmove (if s then 1 else 0)
    | digitMirror s => exact hmove (if s then 3 else 2)
    | digitSwap => exact hmove 4
    | tapeMirror _ => exact hi
    | rom =>
      cases high with
      | false => exact guarded_eq _ g x y hg hi (congrArg (· ^^ β a.val) hi)
      | true => exact hi
    | bulk =>
      cases high with
      | false =>
        have hb := bulk_eq (edge t r a) x y hm
        apply guarded_eq _ g x y hg hi
        exact congr (congrArg Bool.xor hi) hb
      | true => exact hi
    | exchange second u v =>
      rw [heavyRow]
      by_cases hs : Wiring.Color (3 * (a.val / 3)) (if second then 2 else 1)
      · rw [ite_eq_left hs]
        exact htriple (exchangeBit u v (offset a high))
      · rw [ite_eq_right hs]
        exact hi

/-- Ring uses an unpermuted state. In particular, agreement is required on
every mask source here, including reserved Y entries. -/
theorem ring_eq (t : Taps p k) (β : Dye) (i : Site p k r) (x y : Site p k r → Bool)
    (hi : x i = y i)
    (hp : ∀ j, x (source t i (.pair j)) = y (source t i (.pair j)))
    (hm : ∀ j, x (source t i (.mask j)) = y (source t i (.mask j))) :
    (physicalRow t β i .ring).run (x ∘ source t i) =
      (physicalRow t β i .ring).run (y ∘ source t i) := by
  have hrow (f : State 4 → State 16 → Bool) :
      (Row.ring f).run (x ∘ source t i) = (Row.ring f).run (y ∘ source t i) := by
    have h := congr (congrArg f (funext hp)) (funext hm)
    exact h
  cases i with
  | cell a high => exact hrow (fun z v => tritBit high z ((edge t r a).weight v))
  | _ => exact hi

#check heavy_eq
#check ring_eq
#print axioms bulk_eq
#print axioms guarded_eq
#print axioms heavy_eq
#print axioms ring_eq
end ReturnFocus.P7Mask
