import P8Partners
import P8Port
import P8TapeRow
import P8Rest

/-!
On an inactive cell each transfer fixes the output. The five routes
and six triple inputs can be read after the cell/tape exchange. Ring
reads the original neighbour instead, and finds the two current bits
at their unchanged positions in the exchanged triple.
-/
namespace ReturnFocus.P8Light
open ClockCycle Bridge Locality Wiring P7Local P8Swap P8Port P8Core

variable {p k r : Nat}

noncomputable def support (t : Taps p k) (a : Cell p) (b : Bool) :
    List (Site p k r) :=
  let i : Site p k r := .cell a b
  [i, source t i (.pair 2), source t i (.pair 3), source t i (.mask 0)] ++
    pins t i ++
    (List.finRange 5).map (fun j => S (source t i (.route j))) ++
    (List.finRange 6).map (fun j => S (source t i (.triple j)))

theorem length_support (t : Taps p k) (a : Cell p) (b : Bool) :
    (support (r := r) t a b).length = 21 := by
  simp only [support, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange, length_pins]

private theorem own_mem (t : Taps p k) (a : Cell p) (b : Bool) :
    Site.cell a b ∈ support (r := r) t a b := by
  simp [support]

private theorem pins_mem (t : Taps p k) (a : Cell p) (b : Bool)
    {q : Site p k r} (h : q ∈ pins t (.cell a b)) :
    q ∈ support t a b :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))))

private theorem route_mem (t : Taps p k) (a : Cell p) (b : Bool) (j : Fin 5) :
    S (source t (.cell a b) (.route j)) ∈ support (r := r) t a b :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))

private theorem triple_mem (t : Taps p k) (a : Cell p) (b : Bool) (j : Fin 6) :
    S (source t (.cell a b) (.triple j)) ∈ support (r := r) t a b :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

private theorem current (t : Taps p k) (a : Cell p) (b h : Bool) :
    source (r := r) t (.cell a b) (.triple (offset a h)) = .cell a h := by
  have hm := h.toNat_le
  have he : (offset a h).val = 2 * (a.val % 3) + h.toNat := rfl
  have hi : 3 * (a.val / 3) + (offset a h).val / 2 = a.val := by omega
  have hb : (offset a h).val % 2 = h.toNat := by omega
  have hr : residue p a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simp only [source, hi, hr, hb]
  cases h <;> rfl

private theorem pair_mem (t : Taps p k) (a : Cell p) (b : Bool)
    (ha : ¬ Active r a) (j : Fin 4) :
    source t (.cell a b) (.pair j) ∈ support (r := r) t a b := by
  have ht (h : Bool) : Site.cell a h ∈ support (r := r) t a b := by
    have H := triple_mem (r := r) t a b (offset a h)
    rwa [current, S_inactive ha] at H
  have hr : residue p (a.val + 0) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · change Site.cell (residue p (a.val + 0)) false ∈ support (r := r) t a b
    rw [hr]
    exact ht false
  · change Site.cell (residue p (a.val + 0)) true ∈ support (r := r) t a b
    rw [hr]
    exact ht true
  · simp [support]
  · simp [support]

private theorem mask_mem (t : Taps p k) (a : Cell p) (b : Bool)
    (ha : ¬ Active r a) (j : Fin 16) :
    source t (.cell a b) (.mask j) ∈ support (r := r) t a b := by
  have hf : source t (.cell a b) (.mask 0) ∈ support (r := r) t a b := by
    simp [support]
  change (edge t r a).source p j ∈ support (r := r) t a b
  rcases inactive_mask t ha j with e | e
  · rw [e]
    exact hf
  · rw [e]
    exact pins_mem t a b (zero_mem _ _)

/-- A single list for each output bit, uniform over all instructions
and all choices of the static color table. -/
theorem good (t : Taps p k) (a : Cell p) (b : Bool) (ha : ¬ Active r a) :
    Good (r := r) t (.cell a b) := by
  have H := own_mem (r := r) t a b
  refine ⟨support t a b, Nat.le_of_eq (length_support t a b), H, ?_⟩
  intro g
  refine ⟨?_, ?_, H, H, ?_⟩
  · simpa only [U_cell, S_inactive ha, ite_self] using H
  · simpa only [Ui_cell, S_inactive ha, ite_self] using H
  intro β x y h
  have he : Ji g (.cell a b : Site p k r) = .cell a b := by
    simp only [Ji_cell, S_inactive ha, ite_self]
  have hi : x (.cell a b) = y (.cell a b) := h _ (by
    simpa only [J_cell, S_inactive ha, ite_self] using H)
  have plain (hg : Plain g) := plain_eq t β g (.cell a b) x y hg
    (by rw [he]; exact hi) (fun q hq => h q (pins_mem t a b hq))
  cases g with
  | ring =>
    rw [he]
    apply P7Mask.ring_eq t β (.cell a b) x y hi
    · intro j
      apply h
      rw [J_ring]
      exact pair_mem t a b ha j
    · intro j
      apply h
      rw [J_ring]
      exact mask_mem t a b ha j
  | heavy c op =>
    rw [he]
    have hg (u : Port) (hu : c = some u) : x (.y u) = y (.y u) := by
      apply h
      have hz : P8Y.send (.heavy (some u) op) u = 0 := P8Y.send_heavy (some u) op
      rw [hu, J_y, hz]
      exact pins_mem t a b (zero_mem _ _)
    cases hs : usesS (.heavy c op) with
    | false =>
      apply P8Dense.rest t β a b c op x y hs hg hi
      intro j u hj
      apply h
      rw [J_tape, ite_eq_right (by simp [hs]), ← hj]
      exact mask_mem t a b ha j
    | true =>
      apply P8Tape.moving_eq t β a b c op x y hs hg hi
      · intro j
        apply h
        simpa only [source, route, J_cell, hs, ↓reduceIte] using route_mem (r := r) t a b j
      · intro j
        apply h
        simpa only [source, J_cell, hs, ↓reduceIte] using triple_mem (r := r) t a b j
  | _ => exact plain trivial

#check length_support
#check current
#check route_mem
#check triple_mem
#check pair_mem
#check mask_mem
#check good
#print axioms length_support
#print axioms route_mem
#print axioms triple_mem
#print axioms current
#print axioms pair_mem
#print axioms mask_mem
#print axioms good

end ReturnFocus.P8Light
