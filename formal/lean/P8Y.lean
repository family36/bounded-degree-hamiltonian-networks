import P7Route

/-!
Y ports are indexed by row-major addresses.  Process the reversed request
list from its tail.  A fresh request always receives its global column,
even if its old column number is small.  A repeated request does nothing.
The second stage moves the occupied slot of each assigned column to row 0.
-/
namespace ReturnFocus.P8Y
open Locality

def requests (g : Op) : List Port :=
  ((P7Route.wants g).filterMap fun
    | .y h => some h
    | _ => none).reverse

def slot (h : Port) (n : Nat) : Port := ⟨8 * (h.val / 8) + n % 8, by omega⟩
def top (n : Nat) : Port := ⟨n % 8, by omega⟩
def vertical (h : Port) (n : Fin 8) : Port := ⟨8 * n.val + h.val % 8, by omega⟩

def cross (h : Port) : List Port :=
  (List.finRange 8).map (fun n => slot h n.val) ++
    ((List.finRange 8).map (vertical h)).erase h

def front : List Port := [0, 1, 2]

def transpose (a b z : Port) : Port :=
  if z = a then b else if z = b then a else z

def rowF : List Port → Port → Port
  | [], z => z
  | h :: hs, z =>
    if h ∈ hs then rowF hs z
    else transpose (rowF hs h) (slot h hs.length) (rowF hs z)

def rowB : List Port → Port → Port
  | [], z => z
  | h :: hs, z =>
    if h ∈ hs then rowB hs z
    else rowB hs (transpose (rowF hs h) (slot h hs.length) z)

def colF : List Port → Port → Port
  | [], z => z
  | h :: hs, z =>
    if h ∈ hs then colF hs z
    else transpose (slot h hs.length) (top hs.length) (colF hs z)

def colB : List Port → Port → Port
  | [], z => z
  | h :: hs, z =>
    if h ∈ hs then colB hs z
    else colB hs (transpose (slot h hs.length) (top hs.length) z)

def row (g : Op) := rowF (requests g)
def rowInv (g : Op) := rowB (requests g)
def col (g : Op) := colF (requests g)
def colInv (g : Op) := colB (requests g)
def send (g : Op) (h : Port) := col g (row g h)
def back (g : Op) (h : Port) := rowInv g (colInv g h)

theorem send_ring (h : Port) : send .ring h = h := rfl
theorem back_ring (h : Port) : back .ring h = h := rfl
theorem send_nop (h : Port) : send .nop h = h := rfl
theorem back_nop (h : Port) : back .nop h = h := rfl

#check send
#check back
#check cross
#print axioms send_ring
#print axioms back_ring
#print axioms send_nop
#print axioms back_nop

end ReturnFocus.P8Y
