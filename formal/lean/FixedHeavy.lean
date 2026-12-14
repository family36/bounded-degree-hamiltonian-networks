import PortControl
import RomIndex

/-!
All heavy involutions acting only on the ring data are already legal
single-letter pulses after a clock is prepended. Their colour table
is the same global dye, and no tape bit or port is borrowed by the bare
operation itself.
-/
namespace ReturnFocus.FixedHeavy
open ClockCycle Locality PhysicalRing Dispatch PortControl
open Bridge (Dye)
open OpCodes (legal)
open Invariant (Ordinary)
variable {a p k r b s : Nat}

/-- A physical action uniform in all non-data wires, with an optional guard. -/
def OnCells (p : Nat) (u : Heavy) (f : Dye → Sweep.Data p → Sweep.Data p) :=
  ∀ {k r b : Nat} (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (c : Option Port) (x : Frame p k r),
    fire sz t β (.heavy c u) (put sz x) =
      put sz (if enable x c then onData x (f β) else x)

private theorem port_put (sz : b = dim p k r) (x : Frame p k r) (z : Port) :
    toggle (CellBit sz z) (put sz x) = put sz {x with port := toggle z x.port} := by
  apply ext_wire sz
  intro j
  have hh : wire sz j = CellBit sz z ↔ j = .y z := (inject_wire sz).eq_iff
  simp only [toggle,hh,put_wire]
  cases j with
  | y i => simp [PhysicalRing.read,toggle]
  | _ => rfl

variable {u : Heavy} {f : Dye → Sweep.Data p → Sweep.Data p}

theorem unguarded (h : OnCells p u f) (sz : b = dim p k r) (t : Taps p k)
    (β : Dye) (x : Frame p k r) :
    fire sz t β (.heavy none u) (put sz x) = put sz (onData x (f β)) := by
  rw [h sz t β none x]
  simp [enable]

theorem spare (h : OnCells p u f) (inv : ∀ β x, f β (f β x) = x)
    (sz : b = dim p k r) (t : Taps p k) (β : Dye) (z : Port) :
    Spare (CellBit sz z) (fire sz t β (.heavy none u)) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    rw [← put_view sz y,unguarded h,unguarded h]
    simp only [onData,inv]
  · intro y
    rw [← put_view sz y,unguarded h,CellBit,put_wire,put_wire]
    rfl
  · intro y
    rw [← put_view sz y,unguarded h,port_put,port_put,unguarded h]
    rfl

theorem control (h : OnCells p u f) (sz : b = dim p k r) (t : Taps p k)
    (β : Dye) (z : Port) :
    fire sz t β (.heavy (some z) u) =
      controlled (CellBit sz z) (fire sz t β (.heavy none u)) := by
  funext y
  rw [← put_view sz y,controlled,CellBit,put_wire,h,unguarded h]
  simp only [enable,Option.isNone_some,Bool.false_or,Option.getD_some,PhysicalRing.read]
  by_cases hy : (view sz y).port z = true <;> simp [hy]

/-- No restriction on either tap table, and no change of guard or dye. -/
theorem prepend_letter (h : OnCells p u f) (sz : b = dim p k r) (t : Taps p k)
    (t' : Taps p (s+k)) (β : Dye) (c : Option Port) (i : Fin (2^s)) (y : State b) :
    fire (extend sz s) t' β (.heavy c u) (pack (i,y)) =
      pack (i,fire sz t β (.heavy c u) y) := by
  rw [← put_view sz y,pack_eq sz,h,h,pack_eq sz]
  have he : enable (prepend (binary i) (view sz y)) c = enable (view sz y) c := rfl
  rw [he]
  split <;> rfl

theorem bare (h : OnCells p u f) (inv : ∀ β x, f β (f β x) = x)
    (sz : b = dim p k r) (t : Taps p k) : Bare a sz t u := by
  refine ⟨spare h inv sz t,control h sz t,?_⟩
  intro z
  refine ⟨[.heavy (some z) u],?_,?_,?_⟩
  · change 0 < 2^17 * (Hierarchy.s a)^3
    exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
  · simp [Ordinary,legal]
  · intro β i y
    exact prepend_letter h sz t (grow a t) β (some z) i y

theorem fixed_on_cells (p : Nat) (l : ClassGate.Letter) :
    OnCells p (Phase.fixed l) (fun _ => ClassGate.exec l) := by
  intro k r b sz t β c x
  rw [Phase.fire_fixed]
  by_cases hc : enable x c = true <;> simp [hc,onData]

theorem bare_fixed (sz : b = dim p k r) (t : Taps p k) (hp : 0 < p)
    (l : ClassGate.Letter) : Bare a sz t (Phase.fixed l) :=
  bare (fixed_on_cells p l) (fun _ => ClassGate.involution hp l) sz t

theorem bare_mirror (sz : b = dim p k r) (t : Taps p k) (hp : 0 < p)
    (side : Bool) : Bare a sz t (.ringMirror side) := by
  cases side
  · exact bare_fixed sz t hp .reflect0
  · exact bare_fixed sz t hp .reflect1

/-- Every six-bit parameter, not just the ones emitted by Phase, is covered. -/
theorem code_unpack (x : State 6) : Phase.code (Phase.unpack3 x) = x := by
  funext j
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
    simp only [Fin.ext_iff]
    omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrArg Prod.fst (Ring.encode_decode (x 0,x 1))
  · exact congrArg Prod.snd (Ring.encode_decode (x 0,x 1))
  · exact congrArg Prod.fst (Ring.encode_decode (x 2,x 3))
  · exact congrArg Prod.snd (Ring.encode_decode (x 2,x 3))
  · exact congrArg Prod.fst (Ring.encode_decode (x 4,x 5))
  · exact congrArg Prod.snd (Ring.encode_decode (x 4,x 5))

theorem bare_exchange (sz : b = dim p k r) (t : Taps p k) (hp : 0 < p)
    (second : Bool) (u v : State 6) : Bare a sz t (.exchange second u v) := by
  rw [← code_unpack u,← code_unpack v]
  cases second
  · exact bare_fixed sz t hp (.first (Phase.unpack3 u) (Phase.unpack3 v))
  · exact bare_fixed sz t hp (.second (Phase.unpack3 u) (Phase.unpack3 v))

theorem bare_rom (sz : b = dim p k r) (t : Taps p k) (_hp : 0 < p) :
    Bare a sz t .rom := by
  have h : OnCells p .rom RomIndex.toggle := by
    intro k r b sz t β c x
    exact RomIndex.fire_rom sz t β x c
  apply bare h _ sz t
  intro β x
  funext i
  exact Sweep.low_twice _ _

def reroute (σ : Cell p → Cell p) (x : Sweep.Data p) : Sweep.Data p :=
  fun j => x (σ j)

theorem digits_on_cells (p : Nat) (side : Bool) :
    OnCells p (.digitMirror side) (fun _ => reroute (fun j => digitMirror j side)) := by
  intro k r b sz t β c x
  apply ext_wire sz
  intro j
  rw [fire_wire,put_wire]
  cases j with
  | y _ | tape _ => split <;> rfl
  | cell i hi =>
    have hh : (physicalRow (r:=r) t β (.cell i hi) (.heavy c (.digitMirror side))).run
        (fun q => PhysicalRing.read x (source t (.cell i hi) q)) =
      guarded c (pick (x.data i) hi) (x.port (c.getD 0))
        (pick (x.data (digitMirror i side)) hi) := by cases side <;> rfl
    rw [hh]
    unfold guarded enable
    split <;> rfl

theorem swap_on_cells (p : Nat) :
    OnCells p .digitSwap (fun _ => reroute digitSwap) := by
  intro k r b sz t β c x
  apply ext_wire sz
  intro j
  rw [fire_wire,put_wire]
  cases j with
  | y _ | tape _ => split <;> rfl
  | cell i hi =>
    change guarded c (pick (x.data i) hi) (x.port (c.getD 0))
      (pick (x.data (digitSwap i)) hi) = _
    unfold guarded enable
    split <;> rfl

theorem bare_digits (sz : b = dim p k r) (t : Taps p k) (hp : 0 < p)
    (side : Bool) : Bare a sz t (.digitMirror side) := by
  apply bare (digits_on_cells p side) _ sz t
  intro β x
  funext j
  exact congrArg x (RomIndex.digitMirror_twice hp j side)

theorem bare_swap (sz : b = dim p k r) (t : Taps p k) (hp : 0 < p) :
    Bare a sz t .digitSwap := by
  apply bare (swap_on_cells p) _ sz t
  intro β x
  funext j
  exact congrArg x (RomIndex.digitSwap_twice hp j)

#print axioms spare
#print axioms control
#print axioms prepend_letter
#print axioms bare
#print axioms bare_fixed
#print axioms bare_mirror
#print axioms code_unpack
#print axioms bare_exchange
#print axioms bare_rom
#print axioms digits_on_cells
#print axioms swap_on_cells
#print axioms bare_digits
#print axioms bare_swap

end ReturnFocus.FixedHeavy
