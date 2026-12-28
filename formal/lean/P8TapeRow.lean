import P8Core

/-! The four instructions that exchange cell and tape roles read no mask.
The equalities below refer to the original sites, before relocating their inputs. -/
namespace ReturnFocus.P8Tape
open ClockCycle Bridge Locality P7Local P8Core

variable {p k r : Nat}

theorem moving_eq (t : Taps p k) (β : Dye) (a : Cell p) (b : Bool)
    (c : Option Port) (op : Heavy) (x y : Data p k r)
    (hs : usesS (.heavy c op) = true)
    (hg : ∀ h, c = some h → x (.y h) = y (.y h))
    (hi : x (.cell a b) = y (.cell a b))
    (hr : ∀ j, x (source t (.cell a b) (.route j)) = y (source t (.cell a b) (.route j)))
    (ht : ∀ j, x (source t (.cell a b) (.triple j)) = y (source t (.cell a b) (.triple j))) :
    action t β (.heavy c op) x (.cell a b) = action t β (.heavy c op) y (.cell a b) := by
  have hm (j : Fin 5) :
      (move c j).run (x ∘ source t (.cell a b)) =
        (move c j).run (y ∘ source t (.cell a b)) :=
    P7Mask.guarded_eq _ c x y hg hi (hr j)
  cases op with
  | ringMirror s => exact hm (if s then 1 else 0)
  | digitMirror s => exact hm (if s then 3 else 2)
  | digitSwap => exact hm 4
  | exchange second u v =>
    simp only [action, physicalRow, heavyRow]
    by_cases hc : Wiring.Color (3 * (a.val / 3)) (if second then 2 else 1)
    · rw [ite_eq_left hc]
      exact P7Mask.guarded_eq _ c x y hg hi
        (congrArg (exchangeBit u v (offset a b)) (funext ht))
    · rw [ite_eq_right hc]
      exact hi
  | _ => contradiction

#check moving_eq
#print axioms moving_eq
end ReturnFocus.P8Tape
