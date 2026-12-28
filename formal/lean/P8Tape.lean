import P8TapeRow
import P8Inverse
import P8Port

/-! Common support for every physical tape output, including the head
when it is also the first line assigned to an active cell. -/
namespace ReturnFocus.P8Tape
open ClockCycle Bridge Locality P7Local P8Core P8Swap

variable {p k r : Nat}

-- S (tape j) names the old cell output, if any. Each read of that
-- cell is independently relocated, including reads of adjacent cells.
noncomputable def support (t : Taps p k) (j : Fin (k+r)) : List (Site p k r) :=
  [Site.tape j, S (.tape j)] ++ P8Port.pins t (.tape j) ++
    [source t (.tape j) (.route 0), source t (.tape j) (.route 1)] ++
    (List.finRange 5).map (fun u => S (source t (S (.tape j)) (.route u))) ++
    (List.finRange 6).map (fun u => S (source t (S (.tape j)) (.triple u)))

theorem length_support (t : Taps p k) (j : Fin (k+r)) :
    (support t j).length = 21 := by
  simp only [support, List.length_append, P8Port.length_pins, List.length_cons,
    List.length_nil, List.length_map, List.length_finRange]

private theorem pin_mem (t : Taps p k) (j : Fin (k+r)) {q : Site p k r}
    (h : q ∈ P8Port.pins t (.tape j)) : q ∈ support t j := by
  simp only [support, List.mem_append]
  exact .inl (.inl (.inl (.inr h)))

private theorem heavy_eq (t : Taps p k) (j : Fin (k+r)) (β : Dye)
    (c : Option Port) (op : Heavy) (x y : Data p k r)
    (hi : x (Ji (.heavy c op) (.tape j)) = y (Ji (.heavy c op) (.tape j)))
    (h : ∀ q, J (.heavy c op) q ∈ support t j → x q = y q) :
    action t β (.heavy c op) x (Ji (.heavy c op) (.tape j)) =
      action t β (.heavy c op) y (Ji (.heavy c op) (.tape j)) := by
  have hg (u : Port) (hu : c = some u) : x (.y u) = y (.y u) := by
    subst c
    apply h
    rw [J_guard]
    exact pin_mem t j (P8Port.zero_mem _ _)
  by_cases hs : usesS (.heavy c op) = true
  · simp only [Ji_tape, hs, ↓reduceIte] at hi ⊢
    rcases S_tape (p := p) j with hf | ⟨a, b, _, ha⟩
    · rw [hf] at hi ⊢
      rw [tape_idle t β _ hs x, tape_idle t β _ hs y]
      exact hi
    · rw [ha] at hi ⊢
      refine moving_eq t β a b c op x y hs hg hi ?_ ?_
      · intro u
        apply h
        have hu : J (.heavy c op) (source t (.cell a b) (.route u) : Site p k r) =
            S (source t (.cell a b) (.route u)) := by
          simp only [source, route, J_cell, hs, ↓reduceIte]
        rw [hu]
        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨u, List.mem_finRange _, by rw [ha]⟩))))
      · intro u
        apply h
        have hu : J (.heavy c op) (source t (.cell a b) (.triple u) : Site p k r) =
            S (source t (.cell a b) (.triple u)) := by
          simp only [source, J_cell, hs, ↓reduceIte]
        rw [hu]
        exact List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨u, List.mem_finRange _, by rw [ha]⟩))
  · simp only [Ji_tape, ite_eq_right hs] at hi ⊢
    cases op with
    | tapeMirror s =>
      have hr : x (source t (.tape j) (.route (if s then 1 else 0))) =
          y (source t (.tape j) (.route (if s then 1 else 0))) := by
        apply h
        cases s <;> simp [source, route, J_tape, usesS, support]
      exact P7Mask.guarded_eq _ c x y hg hi hr
    | _ => exact hi

theorem good (t : Taps p k) (j : Fin (k+r)) : Good t (.tape j) := by
  have own : Site.tape j ∈ support t j := by simp [support]
  refine ⟨support t j, Nat.le_of_eq (length_support t j), own, ?_⟩
  intro g
  have move_mem : (if usesS g then S (.tape j) else Site.tape j) ∈ support t j := by
    split <;> simp [support]
  refine ⟨by rw [U_tape]; exact move_mem, by rw [Ui_tape]; exact move_mem,
    by rw [V_tape]; exact own, by rw [Vi_tape]; exact own, ?_⟩
  intro β x y h
  have hi : x (Ji g (.tape j)) = y (Ji g (.tape j)) := by
    apply h
    rw [J_Ji]
    exact own
  cases g with
  | heavy c op => exact heavy_eq t j β c op x y hi h
  | ring =>
    rw [Ji_ring] at hi ⊢
    exact hi
  | _ =>
    exact P8Port.plain_eq t β _ (.tape j) x y (by trivial) hi
      (fun q hq => h q (pin_mem t j hq))

#check support
#check length_support
#check heavy_eq
#check good
#print axioms length_support
#print axioms pin_mem
#print axioms heavy_eq
#print axioms good
end ReturnFocus.P8Tape
