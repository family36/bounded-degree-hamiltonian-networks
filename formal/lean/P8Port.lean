import P8Pins
import P8Core
import P8YLaws

/-!
The ordinary gates use one six-site list for all physical output types.
On Y outputs the remaining letters leave the bit at the old port intact.
Row and column moves and their inverses fit in a cross of 15 sites.
-/
namespace ReturnFocus.P8Port
open ClockCycle Bridge Locality Wiring P7Local P8Core

variable {p k r : Nat}

theorem plain_static {g : Op} (hg : Plain g) : usesS g = false := by
  cases g <;> first | rfl | contradiction

/-- Read the old row at Ji and test its sources at J. With no tape
the head's missing source falls back to the old row, covered by hi. -/
theorem plain_eq (t : Taps p k) (β : Dye) (g : Op)
    (i : Site p k r) (x y : Data p k r) (hg : Plain g)
    (hi : x (Ji g i) = y (Ji g i))
    (hp : ∀ q, J g q ∈ pins t i → x q = y q) :
    action t β g x (Ji g i) = action t β g y (Ji g i) := by
  apply plain_read t β g _ x y hg hi
  intro a ha
  cases a with
  | y h =>
    apply hp
    change J g (.y h) ∈ pins t i
    rw [J_y]
    have hf := P8Y.send_front ha
    simp only [P8Y.front, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with h0 | h1 | h2
    · rw [h0]
      exact zero_mem t i
    · rw [h1]
      simp [pins]
    · rw [h2]
      simp [pins]
  | lo | hi =>
    apply hp
    simp [pins, source, terminal, J_cell, plain_static hg]
  | head =>
    simp only [source, terminal]
    split
    · rename_i ht
      apply hp
      simp [pins, source, terminal, ht, J_tape, plain_static hg]
    · exact hi

def portSupport (t : Taps p k) (h : Port) : List (Site p k r) :=
  pins t (.y h) ++ (P8Y.cross h).map Site.y

theorem length_portSupport (t : Taps p k) (h : Port) :
    (portSupport (r := r) t h).length = 21 := by
  simp only [portSupport, List.length_append, length_pins, List.length_map,
    P8Y.length_cross]

private theorem in_cross (t : Taps p k) (h : Port) {u : Port} (hu : u ∈ P8Y.cross h) :
    Site.y u ∈ portSupport (r := r) t h :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨u, hu, rfl⟩))

theorem port_middle (t : Taps p k) (h : Port) (g : Op) (β : Dye) (x y : Data p k r)
    (he : ∀ q, J g q ∈ portSupport t h → x q = y q) :
    action t β g x (Ji g (.y h)) = action t β g y (Ji g (.y h)) := by
  have hi : x (Ji g (.y h)) = y (Ji g (.y h)) := by
    apply he
    rw [Ji_y, J_y, P8Y.send_back]
    exact in_cross t h (P8Y.self_cross h)
  by_cases hg : Plain g
  · exact plain_eq t β g _ x y hg hi (fun q hq => he q (List.mem_append.mpr (.inl hq)))
  rw [Ji_y] at hi ⊢
  cases g with
  | ring => exact hi
  | heavy _ op => cases op <;> exact hi
  | _ => exact (hg trivial).elim

theorem good (t : Taps p k) (h : Port) : Good (r := r) t (.y h) := by
  refine ⟨portSupport t h, Nat.le_of_eq (length_portSupport t h),
    in_cross t h (P8Y.self_cross h), ?_⟩
  intro g
  rw [U_y, Ui_y, V_y, Vi_y]
  exact ⟨in_cross t h (P8Y.row_cross g h), in_cross t h (P8Y.rowInv_cross g h),
    in_cross t h (P8Y.col_cross g h), in_cross t h (P8Y.colInv_cross g h),
    port_middle t h g⟩

#check plain_static
#check plain_eq
#check length_portSupport
#check port_middle
#check good
#print axioms plain_static
#print axioms plain_eq
#print axioms length_portSupport
#print axioms port_middle
#print axioms good

end ReturnFocus.P8Port
