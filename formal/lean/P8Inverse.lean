import P8Core
import P8YLaws

/-!
Both inverse laws concern physical positions, independently of the data,
tap table or color. A guard is read at its new position while its original
identifier stays in the instruction.
-/
namespace ReturnFocus.P8Core
open Locality

variable {p k r : Nat}

private theorem ports_cancel {f h : Port → Port} (he : ∀ u, f (h u) = u)
    (i : Site p k r) : ports f (ports h i) = i := by
  cases i with
  | y u => exact congrArg Site.y (he u)
  | _ => rfl

theorem U_Ui (g : Op) (i : Site p k r) : U g (Ui g i) = i := by
  rw [U, Ui, ports_switchAt, switchAt_twice]
  exact ports_cancel (P8Y.row_rowInv g) i

theorem Ui_U (g : Op) (i : Site p k r) : Ui g (U g i) = i := by
  rw [Ui, U, ports_switchAt, switchAt_twice]
  exact ports_cancel (P8Y.rowInv_row g) i

theorem V_Vi (g : Op) (i : Site p k r) : V g (Vi g i) = i :=
  ports_cancel (P8Y.col_colInv g) i

theorem Vi_V (g : Op) (i : Site p k r) : Vi g (V g i) = i :=
  ports_cancel (P8Y.colInv_col g) i

theorem J_Ji (g : Op) (i : Site p k r) : J g (Ji g i) = i := by
  rw [J, Ji, U_Ui, V_Vi]

theorem Ji_J (g : Op) (i : Site p k r) : Ji g (J g i) = i := by
  rw [Ji, J, Vi_V, Ui_U]

theorem J_heavy (a : Option Port) (e : Heavy) :
    J (.heavy a e) (.y (a.getD 0) : Site p k r) = .y 0 := by
  rw [J_y, P8Y.send_heavy]

theorem J_guard (h : Port) (e : Heavy) :
    J (.heavy (some h) e) (.y h : Site p k r) = .y 0 :=
  J_heavy (some h) e

theorem J_portEdge (h : Port) :
    J (.portEdge h) (.y h : Site p k r) = .y 0 := by
  rw [J_y, P8Y.send_portEdge]

theorem J_no_guard (e : Heavy) (h : Port) :
    J (.heavy none e) (.y h : Site p k r) = .y h := by
  rw [J_y, P8Y.send_no_guard]

#check U_Ui
#check Ui_U
#check V_Vi
#check Vi_V
#check J_Ji
#check Ji_J
#check J_heavy
#check J_guard
#check J_portEdge
#check J_no_guard
#print axioms U_Ui
#print axioms Ui_U
#print axioms V_Vi
#print axioms Vi_V
#print axioms J_Ji
#print axioms Ji_J
#print axioms J_heavy
#print axioms J_guard
#print axioms J_portEdge
#print axioms J_no_guard
end ReturnFocus.P8Core
