import P8Y

namespace ReturnFocus.P8Y
open Locality

private theorem transpose_twice (a b z : Port) :
    transpose a b (transpose a b z) = z := by
  by_cases h : z = a
  · subst z
    by_cases e : b = a <;> simp [transpose, e]
  by_cases e : z = b
  · subst z
    simp [transpose, h]
  simp [transpose, h, e]

private theorem transpose_at (a b : Port) : transpose a b a = b := by
  simp [transpose]

private theorem transpose_off {a b z : Port} (ha : z ≠ a) (hb : z ≠ b) :
    transpose a b z = z := by
  simp [transpose, ha, hb]

private theorem transpose_preserves (f : Port → Nat) (a b z : Port) (e : f a = f b) :
    f (transpose a b z) = f z := by
  unfold transpose
  split
  · subst z
    exact e.symm
  split
  · subst z
    exact e
  rfl

private theorem rowF_rowB (xs : List Port) (z : Port) : rowF xs (rowB xs z) = z := by
  induction xs generalizing z with
  | nil => rfl
  | cons h hs ih =>
    by_cases hh : h ∈ hs <;> simp only [rowF, rowB, hh, ↓reduceIte, ih, transpose_twice]

private theorem rowB_rowF (xs : List Port) (z : Port) : rowB xs (rowF xs z) = z := by
  induction xs with
  | nil => rfl
  | cons h hs ih =>
    by_cases hh : h ∈ hs <;> simp only [rowF, rowB, hh, ↓reduceIte, transpose_twice, ih]

private theorem colF_colB (xs : List Port) (z : Port) : colF xs (colB xs z) = z := by
  induction xs generalizing z with
  | nil => rfl
  | cons h hs ih =>
    by_cases hh : h ∈ hs <;> simp only [colF, colB, hh, ↓reduceIte, ih, transpose_twice]

private theorem colB_colF (xs : List Port) (z : Port) : colB xs (colF xs z) = z := by
  induction xs with
  | nil => rfl
  | cons h hs ih =>
    by_cases hh : h ∈ hs <;> simp only [colF, colB, hh, ↓reduceIte, transpose_twice, ih]

theorem row_rowInv (g : Op) (h : Port) : row g (rowInv g h) = h := rowF_rowB _ _
theorem rowInv_row (g : Op) (h : Port) : rowInv g (row g h) = h := rowB_rowF _ _
theorem col_colInv (g : Op) (h : Port) : col g (colInv g h) = h := colF_colB _ _
theorem colInv_col (g : Op) (h : Port) : colInv g (col g h) = h := colB_colF _ _
theorem send_back (g : Op) (h : Port) : send g (back g h) = h := by
  rw [send, back, row_rowInv, col_colInv]
theorem back_send (g : Op) (h : Port) : back g (send g h) = h := by
  rw [back, send, colInv_col, rowInv_row]

theorem row_ring (h : Port) : row .ring h = h := rfl
theorem rowInv_ring (h : Port) : rowInv .ring h = h := rfl
theorem col_ring (h : Port) : col .ring h = h := rfl
theorem colInv_ring (h : Port) : colInv .ring h = h := rfl
theorem row_nop (h : Port) : row .nop h = h := rfl
theorem rowInv_nop (h : Port) : rowInv .nop h = h := rfl
theorem col_nop (h : Port) : col .nop h = h := rfl
theorem colInv_nop (h : Port) : colInv .nop h = h := rfl

private theorem slot_row (h : Port) (n : Nat) : (slot h n).val / 8 = h.val / 8 := by
  simp only [slot]
  omega

private theorem slot_col (h : Port) (n : Nat) : (slot h n).val % 8 = n % 8 := by
  simp only [slot]
  omega

private theorem top_col (n : Nat) : (top n).val % 8 = n % 8 := by
  simp [top]

private theorem rowF_preserves (xs : List Port) (z : Port) :
    (rowF xs z).val / 8 = z.val / 8 := by
  induction xs generalizing z with
  | nil => rfl
  | cons h hs ih =>
    rw [rowF]
    split
    · exact ih _
    exact (transpose_preserves (fun p => p.val / 8) _ _ _
      ((ih h).trans (slot_row h hs.length).symm)).trans (ih z)

private theorem colF_preserves (xs : List Port) (z : Port) :
    (colF xs z).val % 8 = z.val % 8 := by
  induction xs with
  | nil => rfl
  | cons h hs ih =>
    rw [colF]
    split
    · exact ih
    exact (transpose_preserves (fun p => p.val % 8) _ _ _
      ((slot_col h hs.length).trans (top_col hs.length).symm)).trans ih

private theorem vertical_mem (z h : Port) (he : z.val % 8 = h.val % 8) :
    z ∈ (List.finRange 8).map (vertical h) := by
  let n : Fin 8 := ⟨z.val / 8, by omega⟩
  refine List.mem_map.mpr ⟨n, List.mem_finRange _, ?_⟩
  apply Fin.ext
  simp only [n, vertical]
  omega

theorem length_cross (h : Port) : (cross h).length = 15 := by
  rw [cross, List.length_append, List.length_erase_of_mem (vertical_mem h h rfl)]
  simp

theorem cross_of_row {z h : Port} (he : z.val / 8 = h.val / 8) : z ∈ cross h := by
  let n : Fin 8 := ⟨z.val % 8, by omega⟩
  refine List.mem_append.mpr (.inl (List.mem_map.mpr ⟨n, List.mem_finRange _, ?_⟩))
  apply Fin.ext
  simp only [n, slot]
  omega

theorem self_cross (h : Port) : h ∈ cross h := cross_of_row rfl

theorem cross_of_col {z h : Port} (he : z.val % 8 = h.val % 8) : z ∈ cross h := by
  by_cases e : z = h
  · subst z
    exact self_cross h
  refine List.mem_append.mpr (.inr ?_)
  exact (List.mem_erase_of_ne e).mpr (vertical_mem z h he)

theorem row_cross (g : Op) (h : Port) : row g h ∈ cross h :=
  cross_of_row (rowF_preserves _ _)

theorem rowInv_cross (g : Op) (h : Port) : rowInv g h ∈ cross h := by
  have he := rowF_preserves (requests g) (rowInv g h)
  rw [← row, row_rowInv] at he
  exact cross_of_row he.symm

theorem col_cross (g : Op) (h : Port) : col g h ∈ cross h :=
  cross_of_col (colF_preserves _ _)

theorem colInv_cross (g : Op) (h : Port) : colInv g h ∈ cross h := by
  have he := colF_preserves (requests g) (colInv g h)
  rw [← col, col_colInv] at he
  exact cross_of_col he.symm

private theorem requests_short (g : Op) : (requests g).length ≤ 3 := by
  rw [requests, List.length_reverse]
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  cases g <;> simp [P7Route.wants]

private theorem request_mem {g : Op} {h : Port} (hh : Pin.y h ∈ P7Route.wants g) :
    h ∈ requests g := List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨.y h, hh, rfl⟩)

/-- No preceding column transposition has touched the next free column. -/
private theorem colF_unused (xs : List Port) (z : Port) (hz : xs.length ≤ z.val % 8) :
    colF xs z = z := by
  induction xs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.length_cons] at hz
    rw [colF, ih (by omega)]
    split
    · rfl
    apply transpose_off
    · intro e
      rw [e, slot_col] at hz
      omega
    · intro e
      rw [e, top_col] at hz
      omega

/-- After both stages every requested value occupies a top-row port,
with address strictly smaller than the number of requests. -/
private theorem cover (xs : List Port) (hs : xs.length ≤ 3) (x : Port) (hx : x ∈ xs) :
    (colF xs (rowF xs x)).val < xs.length := by
  induction xs with
  | nil => contradiction
  | cons h xs ih =>
    rw [List.length_cons] at hs
    have hn : xs.length < 3 := hs
    rw [List.length_cons, colF, rowF]
    by_cases hh : h ∈ xs
    · rw [ite_eq_left hh, ite_eq_left hh]
      have hx' : x ∈ xs := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hh
        · exact hx
      exact Nat.lt_succ_of_lt (ih (by omega) hx')
    rw [ite_eq_right hh, ite_eq_right hh]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [transpose_at, colF_unused xs _ (by rw [slot_col]; omega), transpose_at]
      simp only [top]
      omega
    -- The prior request x has a different current image and an earlier
    -- column. Both transpositions for h therefore fix the old result.
    have hprev := ih (by omega) hx
    have hcol := colF_preserves xs (rowF xs x)
    have hne : rowF xs x ≠ rowF xs h := by
      intro e
      have he := congrArg (rowB xs) e
      rw [rowB_rowF, rowB_rowF] at he
      exact hh (he ▸ hx)
    have hslot : rowF xs x ≠ slot h xs.length := by
      intro e
      have hc : (rowF xs x).val % 8 < xs.length := by omega
      rw [e, slot_col] at hc
      omega
    rw [transpose_off hne hslot]
    have hleft : colF xs (rowF xs x) ≠ slot h xs.length := by
      intro e
      have hc : (colF xs (rowF xs x)).val % 8 < xs.length := by omega
      rw [e, slot_col] at hc
      omega
    have hright : colF xs (rowF xs x) ≠ top xs.length := by
      intro e
      rw [e] at hprev
      simp only [top] at hprev
      omega
    rw [transpose_off hleft hright]
    omega

theorem send_lt {g : Op} {h : Port} (hh : Pin.y h ∈ P7Route.wants g) :
    (send g h).val < 3 :=
  Nat.lt_of_lt_of_le (cover _ (requests_short g) _ (request_mem hh)) (requests_short g)

theorem send_front {g : Op} {h : Port} (hh : Pin.y h ∈ P7Route.wants g) :
    send g h ∈ front := by
  have hs := send_lt hh
  simp only [front, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
  change (send g h).val = 0 ∨ (send g h).val = 1 ∨ (send g h).val = 2
  omega

/-- Distinct requests occupy distinct columns already after the row stage. -/
theorem columns_ne {g : Op} {x y : Port} (hx : Pin.y x ∈ P7Route.wants g)
    (hy : Pin.y y ∈ P7Route.wants g) (hne : x ≠ y) :
    (row g x).val % 8 ≠ (row g y).val % 8 := by
  intro he
  have hx' : (send g x).val % 8 = (row g x).val % 8 := colF_preserves _ _
  have hy' : (send g y).val % 8 = (row g y).val % 8 := colF_preserves _ _
  have hxl := send_lt hx
  have hyl := send_lt hy
  have e : send g x = send g y := Fin.ext (by omega)
  have eq := congrArg (back g) e
  rw [back_send, back_send] at eq
  exact hne eq

private theorem send_singleton {g : Op} {h : Port} (hr : requests g = [h]) :
    send g h = 0 := by
  change colF (requests g) (rowF (requests g) h) = 0
  rw [hr]
  simp only [rowF, colF, List.not_mem_nil, ↓reduceIte, transpose_at]
  rfl

theorem send_heavy (a : Option Port) (e : Heavy) :
    send (.heavy a e) (a.getD 0) = 0 := send_singleton rfl

theorem send_portEdge (h : Port) : send (.portEdge h) h = 0 := send_singleton rfl

private theorem transpose_zero (h : Port) : transpose 0 0 h = h := by
  by_cases e : h = 0 <;> simp [transpose, e]

theorem row_no_guard (e : Heavy) (h : Port) : row (.heavy none e) h = h := by
  change rowF [0] h = h
  simp only [rowF, List.not_mem_nil, ↓reduceIte]
  exact transpose_zero h

theorem col_no_guard (e : Heavy) (h : Port) : col (.heavy none e) h = h := by
  change colF [0] h = h
  simp only [colF, List.not_mem_nil, ↓reduceIte]
  exact transpose_zero h

theorem rowInv_no_guard (e : Heavy) (h : Port) : rowInv (.heavy none e) h = h := by
  have hi := rowInv_row (.heavy none e) h
  rwa [row_no_guard] at hi

theorem colInv_no_guard (e : Heavy) (h : Port) : colInv (.heavy none e) h = h := by
  have hi := colInv_col (.heavy none e) h
  rwa [col_no_guard] at hi

theorem send_no_guard (e : Heavy) (h : Port) : send (.heavy none e) h = h := by
  rw [send, row_no_guard, col_no_guard]

theorem back_no_guard (e : Heavy) (h : Port) : back (.heavy none e) h = h := by
  rw [back, colInv_no_guard, rowInv_no_guard]

-- Same initial column, repeated request, and a small column occupied
-- by a later request. Each addresses a distinct branch of the construction.
example : send (.toffoli (.y 0) (.y 8) (.y 16)) 8 = 1 := rfl
example : send (.toffoli (.y 5) (.y 5) (.y 8)) 8 = 2 := rfl
example : send (.toffoli (.y 5) (.y 0) (.y 1)) 0 = 1 := rfl

#check row_rowInv
#print axioms row_rowInv
#check rowInv_row
#print axioms rowInv_row
#check col_colInv
#print axioms col_colInv
#check colInv_col
#print axioms colInv_col
#check send_back
#print axioms send_back
#check back_send
#print axioms back_send
#check row_ring
#print axioms row_ring
#check rowInv_ring
#print axioms rowInv_ring
#check col_ring
#print axioms col_ring
#check colInv_ring
#print axioms colInv_ring
#check row_nop
#print axioms row_nop
#check rowInv_nop
#print axioms rowInv_nop
#check col_nop
#print axioms col_nop
#check colInv_nop
#print axioms colInv_nop
#check length_cross
#print axioms length_cross
#check cross_of_row
#print axioms cross_of_row
#check cross_of_col
#print axioms cross_of_col
#check self_cross
#print axioms self_cross
#check row_cross
#print axioms row_cross
#check rowInv_cross
#print axioms rowInv_cross
#check col_cross
#print axioms col_cross
#check colInv_cross
#print axioms colInv_cross
#check send_lt
#print axioms send_lt
#check send_front
#print axioms send_front
#check columns_ne
#print axioms columns_ne
#check send_heavy
#print axioms send_heavy
#check send_portEdge
#print axioms send_portEdge
#check row_no_guard
#print axioms row_no_guard
#check col_no_guard
#print axioms col_no_guard
#check rowInv_no_guard
#print axioms rowInv_no_guard
#check colInv_no_guard
#print axioms colInv_no_guard
#check send_no_guard
#print axioms send_no_guard
#check back_no_guard
#print axioms back_no_guard

end ReturnFocus.P8Y
