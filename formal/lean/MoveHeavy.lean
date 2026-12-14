import PortControl
import SuffixMachine

namespace ReturnFocus.MoveHeavy
open ClockCycle
open ReturnFocus Dispatch Locality PhysicalRing OpCodes Invariant Assembler Bridge PortControl
variable {p k r b s a : Nat}

def port (v : Frame p k r) (z : Port) := { v with port := Dispatch.toggle z v.port }

theorem flip_port (sz : b = dim p k r) (v : Frame p k r) (z : Port) :
    Dispatch.toggle (CellBit sz z) (put sz v) = put sz (port v z) := by
  apply ext_wire sz
  intro i
  rw [toggle,put_wire,put_wire]
  have h : wire sz i = CellBit sz z ↔ i = .y z :=
    ⟨fun e => inject_wire sz e, fun e => by rw [e]⟩
  simp only [h]
  cases i <;> simp [PhysicalRing.read,port,toggle]

theorem bulk_port (t : Taps p k) (v : Frame p k r) (z : Port) :
    Sweep.bulkMask (reservedAt p) (mask t (port v z)) =
      Sweep.bulkMask (reservedAt p) (mask t v) := by
  funext i
  simp only [Sweep.bulkMask,← reserved_eq t r i,mask]
  cases edge t r i <;> rfl

theorem bulk_comm (t : Taps p k) (v : Frame p k r) (z : Port) :
    port (bulk t v) z = bulk t (port v z) := by
  have he : Sweep.bulk (reservedAt p) (mask t (port v z)) v.data =
      Sweep.bulk (reservedAt p) (mask t v) v.data := by
    funext i
    rw [Sweep.bulk,bulk_port]
    rfl
  change {port v z with data := Sweep.bulk (reservedAt p) (mask t v) v.data} =
    {port v z with data := Sweep.bulk (reservedAt p) (mask t (port v z)) v.data}
  rw [he]

theorem bulk_twice (t : Taps p k) (v : Frame p k r) :
    bulk t (bulk t v) = v := by
  have hm : mask t (bulk t v) = mask t v := mask_data _ _ _
  unfold bulk
  unfold bulk at hm
  rw [hm]
  change {v with data := Sweep.bulk _ _ (Sweep.bulk _ _ v.data)} = v
  have h : Sweep.bulk (reservedAt p) (mask t v)
      (Sweep.bulk (reservedAt p) (mask t v) v.data) = v.data := by
    funext i
    exact Sweep.low_twice _ _
  rw [h]

theorem free_bulk (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (v : Frame p k r) :
    fire sz t β (.heavy none .bulk) (put sz v) = put sz (bulk t v) :=
  fire_bulk sz t β v none

theorem bare_bulk (sz : b = dim p k r) (t : Taps p k)
    (hf : Free a t) (ha : 0 < a) (hp : 2*a+5 ≤ p) :
    Bare a sz t .bulk := by
  refine ⟨?_,?_,?_⟩
  · intro β z
    refine ⟨?_,?_,?_⟩
    · intro x
      rw [← put_view sz x,free_bulk,free_bulk,bulk_twice]
    · intro x
      rw [← put_view sz x,free_bulk,CellBit,put_wire,put_wire]
      rfl
    · intro x
      rw [← put_view sz x,free_bulk,flip_port,flip_port,free_bulk,bulk_comm]
  · intro β z
    funext y
    rw [← put_view sz y,controlled,CellBit,put_wire,free_bulk,fire_bulk]
    exact apply_ite (put sz) ((view sz y).port z = true) (bulk t (view sz y)) (view sz y)
  · intro z
    exact ⟨Phase.bulkWord a (some z),Phase.bulk_bound a _,Phase.bulk_ordinary _ _,
      fun β => Phase.bulk_run sz ha hp t hf β (some z)⟩

def move (side : Bool) : Site p k r → Site p k r
  | .tape i => .tape (mirror i side)
  | u => u

theorem tape_wire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (side : Bool) (x : State b) (i : Site p k r) :
    fire sz t β (.heavy none (.tapeMirror side)) x (wire sz i) =
      x (wire sz (move side i)) := by
  rw [PrefixMachine.one]
  cases i with
  | cell i h => cases h <;> rfl
  | y => rfl
  | tape i => cases side <;> rfl

theorem back (side : Bool) (i : Site p k r) : move side (move side i) = i := by
  cases i <;> simp [move,Route.mirror_twice]

theorem bare_tape (sz : b = dim p k r) (t : Taps p k) (side : Bool) :
    Bare a sz t (.tapeMirror side) := by
  refine ⟨?_,?_,?_⟩
  · intro β z
    refine ⟨?_,?_,?_⟩
    · intro x
      apply ext_wire sz
      intro i
      rw [tape_wire,tape_wire,back]
    · intro x
      exact tape_wire sz t β side x (.y z)
    · intro x
      apply ext_wire sz
      intro i
      rw [toggle,tape_wire,tape_wire,toggle]
      have h : wire sz i = CellBit sz z ↔ wire sz (move side i) = CellBit sz z := by
        constructor
        · intro e
          have h' : i = .y z := inject_wire sz e
          rw [h']; rfl
        · intro e
          have h' : move side i = .y z := inject_wire sz e
          rw [← back side i,h']; rfl
      by_cases hh : wire sz i = CellBit sz z
      · rw [ite_eq_left hh,ite_eq_left (h.mp hh)]
      · rw [ite_eq_right hh,ite_eq_right (mt h.mpr hh)]
  · intro β z; exact funext (SuffixMachine.old_conditional sz t β z side)
  · intro z
    have hs : 0 < Hierarchy.s a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    refine ⟨SuffixMachine.word (Hierarchy.s a) (k+r) z side,?_,
      SuffixMachine.word_ordinary _ _ _ _,
      fun β => SuffixMachine.controlled_eq _ sz t (grow a t) β z side⟩
    exact Nat.le_trans (SuffixMachine.word_budget _ _ _ _ hs)
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hs (by decide)))

#print axioms flip_port
#print axioms bulk_comm
#print axioms bulk_twice
#print axioms bare_bulk
#print axioms bare_tape
end ReturnFocus.MoveHeavy
