import P7Pack
import P7Route

/-!
The six gate inputs are indexed by the current physical output, even
when the old output was a different port. A missing head defaults to
the output itself. Rows away from all terminals and the reserved low
bits remain idle on every plain instruction.
-/
namespace ReturnFocus.P8Port
open ClockCycle Bridge Locality Wiring P7Local

variable {p k r : Nat}

def pins (t : Taps p k) (i : Site p k r) : List (Site p k r) :=
  [.y 0, .y 1, .y 2, source t i (.pin .lo), source t i (.pin .hi),
    source t i (.pin .head)]

theorem length_pins (t : Taps p k) (i : Site p k r) :
    (pins t i).length = 6 := rfl

theorem zero_mem (t : Taps p k) (i : Site p k r) : Site.y 0 ∈ pins t i :=
  List.mem_cons.mpr (.inl rfl)

def Plain : Op → Prop
  | .heavy _ _ | .ring => False
  | _ => True

theorem plain_idle (t : Taps p k) (β : Dye) (g : Op)
    (i : Site p k r) (hg : Plain g)
    (ht : ∀ a, terminal p k r a ≠ some i)
    (he : ∀ h, ∀ b : Cell p, i = .cell b false → b.val ≠ reserved h) :
    physicalRow t β i g = idle := by
  cases g with
  | heavy | ring => contradiction
  | portEdge h =>
    cases i with
    | cell a b =>
      cases b
      · simp [physicalRow, he h a rfl]
      · rfl
    | _ => rfl
  | _ => simp [physicalRow, gate, ht]

theorem plain_nonterminal (t : Taps p k) (β : Dye) (g : Op)
    (i : Site p k r) (x y : Data p k r) (hg : Plain g)
    (hi : x i = y i) (ht : ∀ a, terminal p k r a ≠ some i)
    (he : ∀ h, ∀ b : Cell p, i = .cell b false → b.val ≠ reserved h) :
    action t β g x i = action t β g y i := by
  simp only [action, plain_idle t β g i hg ht he]
  exact hi

/-- In original coordinates, a plain instruction reads its own row
and the requested pins. In particular the reserved target of portEdge
is computed from the original port number. -/
theorem plain_read (t : Taps p k) (β : Dye) (g : Op)
    (i : Site p k r) (x y : Data p k r) (hg : Plain g)
    (hi : x i = y i) (hp : ∀ a, a ∈ P7Route.wants g →
      x (source t i (.pin a)) = y (source t i (.pin a))) :
    action t β g x i = action t β g y i := by
  cases g with
  | heavy | ring => contradiction
  | nop => exact hi
  | flip u =>
    have hu := hp u (by simp [P7Route.wants])
    exact gate_eq t i u u u (fun b _ _ => !b) x y hi hu hu
  | cnot a u =>
    have ha := hp a (by simp [P7Route.wants])
    exact gate_eq t i u a a (fun b c _ => b ^^ c) x y hi ha ha
  | toffoli a b u =>
    exact gate_eq t i u a b (fun z c d => z ^^ (c && d)) x y hi
      (hp a (by simp [P7Route.wants])) (hp b (by simp [P7Route.wants]))
  | swap a b =>
    simp only [action, physicalRow]
    split
    · have hb := hp b (by simp [P7Route.wants])
      exact gate_eq t i a b b (fun _ v _ => v) x y hi hb hb
    · have ha := hp a (by simp [P7Route.wants])
      exact gate_eq t i b a a (fun _ v _ => v) x y hi ha ha
  | portEdge h => exact portEdge_eq t β i h x y hi (hp (.y h) (by simp [P7Route.wants]))

#check pins
#check Plain
#check plain_nonterminal
#check plain_read
#print axioms length_pins
#print axioms zero_mem
#print axioms plain_idle
#print axioms plain_nonterminal
#print axioms plain_read

end ReturnFocus.P8Port
