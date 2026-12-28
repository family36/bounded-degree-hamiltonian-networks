import P7Local
import P8Swap
import P8Y

/-!
An instruction moves a value from i to U g i and then to J g i.
Ji g i is therefore the original row evaluated at physical output i.
The row budget in Good is common to all instructions and colors.
-/
namespace ReturnFocus.P8Core
open ClockCycle Bridge Locality Wiring P7Local P8Swap

variable {p k r : Nat}

/-- Only the four operations on cell groups leave the tape free for this exchange. -/
def usesS : Op → Bool
  | .heavy _ (.ringMirror _) | .heavy _ (.digitMirror _) |
    .heavy _ .digitSwap | .heavy _ (.exchange _ _ _) => true
  | _ => false

theorem tape_idle (t : Taps p k) (β : Dye) (g : Op) (hg : usesS g = true)
    (x : Data p k r) (j : Fin (k+r)) :
    action t β g x (.tape j) = x (.tape j) := by
  cases g with
  | heavy _ e => cases e <;> first | rfl | contradiction
  | _ => contradiction

def ports (f : Port → Port) : Site p k r → Site p k r
  | .y h => .y (f h)
  | .cell a b => .cell a b
  | .tape j => .tape j

noncomputable def switchAt (g : Op) (i : Site p k r) : Site p k r :=
  if usesS g then S i else i

theorem switchAt_y (g : Op) (h : Port) :
    switchAt g (.y h : Site p k r) = .y h := by
  simp only [switchAt, S_y, ite_self]

theorem switchAt_twice (g : Op) (i : Site p k r) : switchAt g (switchAt g i) = i := by
  unfold switchAt
  split
  · exact S_S _
  · rfl

/-- S cannot send a cell or a tape position to a port, since it fixes
every port and is its own inverse. -/
theorem ports_switchAt (f : Port → Port) (g : Op) (i : Site p k r) :
    ports f (switchAt g i) = switchAt g (ports f i) := by
  cases i with
  | y u => simp only [switchAt_y, ports]
  | cell a b =>
    rw [ports]
    cases he : switchAt g (.cell a b : Site p k r) with
    | y u =>
      have h := congrArg (switchAt g) he
      rw [switchAt_twice, switchAt_y] at h
      contradiction
    | _ => rfl
  | tape j =>
    rw [ports]
    cases he : switchAt g (.tape j : Site p k r) with
    | y u =>
      have h := congrArg (switchAt g) he
      rw [switchAt_twice, switchAt_y] at h
      contradiction
    | _ => rfl

noncomputable def U (g : Op) (i : Site p k r) := switchAt g (ports (P8Y.row g) i)
noncomputable def Ui (g : Op) (i : Site p k r) := switchAt g (ports (P8Y.rowInv g) i)
def V (g : Op) (i : Site p k r) := ports (P8Y.col g) i
def Vi (g : Op) (i : Site p k r) := ports (P8Y.colInv g) i
noncomputable def J (g : Op) (i : Site p k r) := V g (U g i)
noncomputable def Ji (g : Op) (i : Site p k r) := Ui g (Vi g i)

/-- The physical list covers the idle step and both directions of each
move. During the middle step x and y are given in the original coordinates. -/
def Good (t : Taps p k) (i : Site p k r) : Prop :=
  ∃ l : List (Site p k r), l.length ≤ 21 ∧ i ∈ l ∧ ∀ g : Op,
    U g i ∈ l ∧ Ui g i ∈ l ∧ V g i ∈ l ∧ Vi g i ∈ l ∧
      ∀ (β : Dye) (x y : Data p k r),
        (∀ q, J g q ∈ l → x q = y q) →
        action t β g x (Ji g i) = action t β g y (Ji g i)

theorem U_y (g : Op) (h : Port) :
    U g (.y h : Site p k r) = .y (P8Y.row g h) := switchAt_y _ _
theorem Ui_y (g : Op) (h : Port) :
    Ui g (.y h : Site p k r) = .y (P8Y.rowInv g h) := switchAt_y _ _
theorem V_y (g : Op) (h : Port) :
    V g (.y h : Site p k r) = .y (P8Y.col g h) := rfl
theorem Vi_y (g : Op) (h : Port) :
    Vi g (.y h : Site p k r) = .y (P8Y.colInv g h) := rfl
theorem J_y (g : Op) (h : Port) :
    J g (.y h : Site p k r) = .y (P8Y.send g h) := by
  rw [J, U_y, V_y]
  rfl
theorem Ji_y (g : Op) (h : Port) :
    Ji g (.y h : Site p k r) = .y (P8Y.back g h) := by
  rw [Ji, Vi_y, Ui_y]
  rfl

theorem U_cell (g : Op) (a : Cell p) (b : Bool) :
    U g (.cell a b : Site p k r) = if usesS g then S (.cell a b) else .cell a b := rfl
theorem Ui_cell (g : Op) (a : Cell p) (b : Bool) :
    Ui g (.cell a b : Site p k r) = if usesS g then S (.cell a b) else .cell a b := rfl
theorem V_cell (g : Op) (a : Cell p) (b : Bool) :
    V g (.cell a b : Site p k r) = .cell a b := rfl
theorem Vi_cell (g : Op) (a : Cell p) (b : Bool) :
    Vi g (.cell a b : Site p k r) = .cell a b := rfl
theorem J_cell (g : Op) (a : Cell p) (b : Bool) :
    J g (.cell a b : Site p k r) = if usesS g then S (.cell a b) else .cell a b := by
  rw [J, V, U, ports_switchAt]
  rfl
theorem Ji_cell (g : Op) (a : Cell p) (b : Bool) :
    Ji g (.cell a b : Site p k r) = if usesS g then S (.cell a b) else .cell a b := rfl

theorem U_tape (g : Op) (j : Fin (k+r)) :
    U g (.tape j : Site p k r) = if usesS g then S (.tape j) else .tape j := rfl
theorem Ui_tape (g : Op) (j : Fin (k+r)) :
    Ui g (.tape j : Site p k r) = if usesS g then S (.tape j) else .tape j := rfl
theorem V_tape (g : Op) (j : Fin (k+r)) :
    V g (.tape j : Site p k r) = .tape j := rfl
theorem Vi_tape (g : Op) (j : Fin (k+r)) :
    Vi g (.tape j : Site p k r) = .tape j := rfl
theorem J_tape (g : Op) (j : Fin (k+r)) :
    J g (.tape j : Site p k r) = if usesS g then S (.tape j) else .tape j := by
  rw [J, V, U, ports_switchAt]
  rfl
theorem Ji_tape (g : Op) (j : Fin (k+r)) :
    Ji g (.tape j : Site p k r) = if usesS g then S (.tape j) else .tape j := rfl

theorem J_ring (i : Site p k r) : J .ring i = i := by cases i <;> rfl
theorem Ji_ring (i : Site p k r) : Ji .ring i = i := by cases i <;> rfl
theorem J_nop (i : Site p k r) : J .nop i = i := by cases i <;> rfl
theorem Ji_nop (i : Site p k r) : Ji .nop i = i := by cases i <;> rfl

#check Good
#check tape_idle
#check ports_switchAt
#check J_cell
#check Ji_cell
#check J_tape
#check Ji_tape
#check J_y
#check Ji_y
#print axioms Good
#print axioms tape_idle
#print axioms switchAt_twice
#print axioms ports_switchAt
#print axioms J_cell
#print axioms Ji_cell
#print axioms J_tape
#print axioms Ji_tape
#print axioms J_y
#print axioms Ji_y
#print axioms J_ring
#print axioms Ji_ring
#print axioms J_nop
#print axioms Ji_nop
end ReturnFocus.P8Core
