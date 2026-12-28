import Locality

/-!
The permutation for a physical letter sends the value at port h to send g h.
Hence reading the permuted state uses back g, and restoring it uses send g.
The two banks never exchange values. Within each bank the first three ports
suffice to access all Y operands of a letter during its conjugated action.
-/
namespace ReturnFocus.P7Route
open Locality

def wants : Op → List Pin
  | .nop | .ring => []
  | .flip u => [u]
  | .cnot a u => [a, u]
  | .toffoli a b u => [a, b, u]
  | .swap a b => [a, b]
  | .portEdge h => [.y h]
  | .heavy g _ => [.y (g.getD 0)]

private def asPort : Pin → Option Port
  | .y h => some h
  | _ => none

/-- Reverse for right-to-left recursion, processing operands in written order. -/
private def requests (g : Op) := ((wants g).filterMap asPort).reverse

private theorem short (g : Op) : (requests g).length ≤ 3 := by
  rw [requests, List.length_reverse]
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  cases g <;> simp [wants]

/-- The physical addresses of a bank are 32 times its number plus the offset. -/
private def addr (h : Port) (n : Nat) : Port :=
  ⟨32 * (h.val / 32) + n % 32, by omega⟩

private theorem addr_bank (h : Port) (n : Nat) :
    (addr h n).val / 32 = h.val / 32 := by
  simp only [addr]
  omega

private theorem addr_pos {h : Port} {n : Nat} (hn : n < 3) :
    (addr h n).val % 32 = n := by
  simp only [addr]
  omega

def bank (h : Port) : List Port := (List.finRange 32).map (fun j => addr h j.val)
def front : List Port := [0, 1, 2, 32, 33, 34]

theorem length_bank (h : Port) : (bank h).length = 32 := by simp [bank]
theorem length_front : front.length = 6 := rfl

theorem mem_bank {j h : Port} : j ∈ bank h ↔ j.val / 32 = h.val / 32 := by
  constructor
  · intro hj
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hj
    exact addr_bank _ _
  · intro he
    let n : Fin 32 := ⟨j.val % 32, by omega⟩
    refine List.mem_map.mpr ⟨n, List.mem_finRange _, ?_⟩
    apply Fin.ext
    simp only [addr, n]
    omega

theorem self_bank (h : Port) : h ∈ bank h := mem_bank.mpr rfl

theorem mem_front {h : Port} : h ∈ front ↔ h.val % 32 < 3 := by
  simp only [front, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
  change (h.val = 0 ∨ h.val = 1 ∨ h.val = 2 ∨ h.val = 32 ∨ h.val = 33 ∨
    h.val = 34) ↔ _
  omega

/-! Processing request n, the port currently carrying the requested value
is x. If already inside the first n slots of its bank, it stays there.
Otherwise transpose it with offset n in the same bank. -/

private def place (n : Nat) (x z : Port) : Port :=
  if x.val % 32 < n then z else
  if z = x then addr x n else if z = addr x n then x else z

private theorem place_twice (n : Nat) (x z : Port) :
    place n x (place n x z) = z := by
  by_cases hx : x.val % 32 < n
  · simp [place, hx]
  by_cases hz : z = x
  · subst z
    by_cases he : addr x n = x <;> simp [place, hx, he]
  by_cases ha : z = addr x n
  · subst z
    simp [place, hx, hz]
  simp [place, hx, hz, ha]

private theorem place_bank (n : Nat) (x z : Port) :
    (place n x z).val / 32 = z.val / 32 := by
  unfold place
  split
  · rfl
  split
  · subst z
    exact addr_bank _ _
  split
  · subst z
    exact (addr_bank _ _).symm
  rfl

private theorem place_old {n : Nat} (hn : n < 3) (x z : Port)
    (hz : z.val % 32 < n) : place n x z = z := by
  have ha : (addr x n).val % 32 = n := addr_pos hn
  unfold place
  split
  · rfl
  split
  · subst z
    omega
  split
  · subst z
    omega
  rfl

private theorem place_new {n : Nat} (hn : n < 3) (x : Port) :
    (place n x x).val % 32 < n + 1 := by
  unfold place
  split
  · omega
  rw [ite_eq_left rfl, addr_pos hn]
  omega

private def fwd : List Port → Port → Port
  | [], z => z
  | x :: xs, z => place xs.length (fwd xs x) (fwd xs z)

private def rev : List Port → Port → Port
  | [], z => z
  | x :: xs, z => rev xs (place xs.length (fwd xs x) z)

private theorem fwd_rev (xs : List Port) (z : Port) : fwd xs (rev xs z) = z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => rw [rev, fwd, ih, place_twice]

private theorem rev_fwd (xs : List Port) (z : Port) : rev xs (fwd xs z) = z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [fwd, rev, place_twice, ih]

private theorem fwd_bank (xs : List Port) (z : Port) :
    (fwd xs z).val / 32 = z.val / 32 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [fwd, place_bank, ih]

private theorem fwd_cover (xs : List Port) (hs : xs.length ≤ 3) (z : Port)
    (hz : z ∈ xs) : (fwd xs z).val % 32 < xs.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.length_cons] at hs
    have hn : xs.length < 3 := hs
    rw [fwd, List.length_cons]
    rcases List.mem_cons.mp hz with rfl | hz
    · exact place_new hn _
    · have prev := ih (by omega) hz
      rw [place_old hn _ _ prev]
      omega

def send (g : Op) := fwd (requests g)
def back (g : Op) := rev (requests g)

theorem send_back (g : Op) (h : Port) : send g (back g h) = h := fwd_rev _ _
theorem back_send (g : Op) (h : Port) : back g (send g h) = h := rev_fwd _ _
theorem send_bank (g : Op) (h : Port) : send g h ∈ bank h := mem_bank.mpr (fwd_bank _ _)

theorem back_bank (g : Op) (h : Port) : back g h ∈ bank h := by
  have hb := mem_bank.mp (send_bank g (back g h))
  rw [send_back] at hb
  exact mem_bank.mpr hb.symm

theorem send_front {g : Op} {h : Port} (hh : Pin.y h ∈ wants g) : send g h ∈ front := by
  have hmem : h ∈ requests g :=
    List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨.y h, hh, rfl⟩)
  exact mem_front.mpr (Nat.lt_of_lt_of_le (fwd_cover _ (short g) _ hmem) (short g))

theorem send_ring (h : Port) : send .ring h = h := rfl
theorem back_ring (h : Port) : back .ring h = h := rfl

variable {p k r : Nat}

def push (g : Op) : Site p k r → Site p k r
  | .y h => .y (send g h)
  | .cell i hi => .cell i hi
  | .tape j => .tape j

def pull (g : Op) : Site p k r → Site p k r
  | .y h => .y (back g h)
  | .cell i hi => .cell i hi
  | .tape j => .tape j

theorem push_pull (g : Op) (i : Site p k r) : push g (pull g i) = i := by
  cases i <;> simp only [push, pull, send_back]

theorem pull_push (g : Op) (i : Site p k r) : pull g (push g i) = i := by
  cases i <;> simp only [push, pull, back_send]

theorem push_ring (i : Site p k r) : push .ring i = i := by cases i <;> rfl
theorem pull_ring (i : Site p k r) : pull .ring i = i := by cases i <;> rfl
theorem push_nop (i : Site p k r) : push .nop i = i := by cases i <;> rfl
theorem pull_nop (i : Site p k r) : pull .nop i = i := by cases i <;> rfl

#check send_front
#check push_pull
#check pull_push
#print axioms length_bank
#print axioms length_front
#print axioms self_bank
#print axioms send_bank
#print axioms back_bank
#print axioms send_front
#print axioms push_pull
#print axioms pull_push
#print axioms push_ring
#print axioms pull_ring
#print axioms push_nop
#print axioms pull_nop

end ReturnFocus.P7Route
