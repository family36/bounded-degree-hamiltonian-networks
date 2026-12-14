import PhysicalRing
import Alphabet
import Assembler
import ClassGate
import MaskGate

/-!
Translation from the ring-level alphabets to lists of Locality.Op.
These are actual Assembler runs over all data, without initialized bits.
-/
namespace ReturnFocus.Phase
open ClockCycle
open ReturnFocus.Locality
open ReturnFocus.PhysicalRing
open ReturnFocus.Bridge
open ReturnFocus.Wiring (width)
open ReturnFocus.ClassGate (Triple Letter Physical)
open ReturnFocus.OpCodes (legal)

variable {p k r b a : Nat}

/-- Six physical bits, in low-high order at each of the three cells. -/
def code (u : Triple) : State 6 :=
  fun j => pick (ClassGate.part u (j.val/2)) (j.val%2 == 1)

def unpack3 (x : State 6) : Triple :=
  (Ring.decode (x 0,x 1), Ring.decode (x 2,x 3), Ring.decode (x 4,x 5))

theorem unpack_code (u : Triple) : unpack3 (code u) = u := by
  change (Ring.decode (Ring.encode u.1), Ring.decode (Ring.encode u.2.1),
    Ring.decode (Ring.encode u.2.2)) = u
  rw [Ring.decode_encode,Ring.decode_encode,Ring.decode_encode]

theorem same (t x : Triple) :
    (List.finRange 6).all (fun i => code t i == code x i) = true ↔ t = x := by
  simp only [List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq]
  constructor
  · intro h
    exact (unpack_code t).symm.trans ((congrArg unpack3 (funext h)).trans (unpack_code x))
  · intro h
    rw [h]
    exact fun _ => rfl

theorem exchange_code (t x y : Triple) (j : Fin 6) :
    exchangeBit (code x) (code y) j (code t) = code (ClassGate.swap x y t) j := by
  unfold exchangeBit ClassGate.swap
  split
  next h => rw [ite_eq_left ((same _ _).mp h)]
  next h =>
    rw [ite_eq_right (mt (same _ _).mpr h)]
    split
    next h' => rw [ite_eq_left ((same _ _).mp h')]
    next h' => rw [ite_eq_right (mt (same _ _).mpr h')]

theorem base_val (i : Cell p) :
    (ClassGate.tileBase i).val = 3*(i.val/3) := by
  simp only [ClassGate.tileBase]
  omega

theorem base_back (i : Cell p) :
    Sweep.shift (ClassGate.tileBase i) (i.val%3) = i := by
  apply Fin.ext
  simp only [Sweep.shift,base_val]
  rw [show 3*(i.val/3)+i.val%3 = i.val by omega,Nat.mod_eq_of_lt i.isLt]

theorem code_at (i : Cell p) (hi : Bool) (t : Triple) :
    code t (offset i hi) = pick (ClassGate.part t (i.val%3)) hi := by
  have h := hi.toNat_le
  have hd : (offset i hi).val/2 = i.val%3 := by simp only [offset]; omega
  have hm : ((offset i hi).val%2 == 1) = hi := by
    cases hi <;> simp [offset] <;> omega
  simp only [code,hd,hm]

theorem input3 (z : Frame p k r) (t : Taps p k) (i : Cell p) (hi : Bool) :
    (fun j => PhysicalRing.read z (source t (.cell i hi) (.triple j))) =
    code (ClassGate.triple z.data (ClassGate.tileBase i)) := by
  funext j
  have he : residue p (3*(i.val/3)+j.val/2) =
      Sweep.shift (ClassGate.tileBase i) (j.val/2) := by
    apply Fin.ext
    simp only [residue,Sweep.shift,base_val]
  simp only [source,PhysicalRing.read,code,
    ClassGate.part_triple z.data _ (show j.val/2 < 3 by omega),he]

theorem mirror_false (i : Cell p) : mirror i false = ClassGate.mirror0 i := rfl

theorem mirror_true (i : Cell p) : mirror i true = ClassGate.mirror1 i := by
  apply Fin.ext
  simp only [mirror,Bool.toNat_true,ClassGate.mirror1,ClassGate.mirror0,
    Sweep.shift,Nat.mod_add_mod]
  rw [show 3^p+1-i.val = 3^p-i.val+1 by omega]

def pigment (second : Bool) := if second then 2 else 1

theorem color_code (i : Cell p) (second : Bool) :
    ClassGate.dye (pigment second) (ClassGate.tileBase i) = true ↔
      Wiring.Color (3*(i.val/3)) (if second then 2 else 1) := by
  have h0 : 0 < pigment second := by cases second <;> decide
  have h3 : pigment second < 3 := by cases second <;> decide
  rw [ClassGate.dye_iff _ h0 h3,base_val]
  rfl

/-- Physical six-bit comparison and swap, with control optional.
    Neither the port nor any input outside the static triple is modified. -/
theorem paint_wire (z : Frame p k r) (t : Taps p k) (β : Dye) (g : Option Port)
    (second : Bool) (x y : Triple) (i : Cell p) (hi : Bool) :
    (physicalRow (r:=r) t β (.cell i hi) (.heavy g (.exchange second (code x) (code y)))).run
      (fun u => PhysicalRing.read z (source t (.cell i hi) u)) =
    pick (if enable z g then ClassGate.paint (pigment second) x y z.data i
      else z.data i) hi := by
  have hu : ClassGate.part (ClassGate.triple z.data (ClassGate.tileBase i)) (i.val%3) =
      z.data i := by
    rw [ClassGate.part_triple _ _ (Nat.mod_lt _ (by decide)),base_back]
  simp only [physicalRow,heavyRow,ClassGate.paint]
  by_cases hc : ClassGate.dye (pigment second) (ClassGate.tileBase i) = true
  · rw [ite_eq_left ((color_code _ _).mp hc),ite_eq_left hc]
    change guarded g (pick (z.data i) hi) (z.port (g.getD 0))
      (exchangeBit (code x) (code y) (offset i hi)
        (fun j => PhysicalRing.read z (source t (.cell i hi) (.triple j)))) = _
    rw [input3,exchange_code,code_at]
    unfold guarded enable
    split <;> rfl
  · rw [ite_eq_right (mt (color_code _ _).mpr hc),ite_eq_right hc,hu]
    split <;> rfl

def fixed : Letter → Heavy
  | .reflect0 => .ringMirror false
  | .reflect1 => .ringMirror true
  | .first x y => .exchange false (code x) (code y)
  | .second x y => .exchange true (code x) (code y)

theorem fixed_wire (z : Frame p k r) (t : Taps p k) (β : Dye) (g : Option Port)
    (l : Letter) (i : Cell p) (hi : Bool) :
    (physicalRow (r:=r) t β (.cell i hi) (.heavy g (fixed l))).run
      (fun u => PhysicalRing.read z (source t (.cell i hi) u)) =
    pick (if enable z g then ClassGate.exec l z.data i else z.data i) hi := by
  cases l with
  | first x y => exact paint_wire z t β g false x y i hi
  | second x y => exact paint_wire z t β g true x y i hi
  | reflect0 =>
    change guarded g (pick (z.data i) hi) (z.port (g.getD 0))
      (pick (z.data (mirror i false)) hi) = _
    rw [mirror_false]
    unfold guarded enable
    split <;> rfl
  | reflect1 =>
    change guarded g (pick (z.data i) hi) (z.port (g.getD 0))
      (pick (z.data (mirror i true)) hi) = _
    rw [mirror_true]
    unfold guarded enable
    split <;> rfl

def emit (g : Option Port) : Physical → Op
  | none => .heavy g .bulk
  | some l => .heavy g (fixed l)

theorem fire_fixed (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : Option Port) (l : Letter) (z : Frame p k r) :
    fire sz t β (.heavy g (fixed l)) (put sz z) =
      put sz (onData z (fun u => if enable z g then ClassGate.exec l u else u)) := by
  apply ext_wire sz
  intro i
  rw [fire_wire,put_wire]
  cases i with
  | y => cases l <;> rfl
  | tape => cases l <;> rfl
  | cell i hi =>
    rw [fixed_wire]
    simp only [PhysicalRing.read,onData]
    split <;> rfl

theorem fire_emit (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : Option Port) (l : Physical) (z : Frame p k r) :
    fire sz t β (emit g l) (put sz z) =
      put sz (onData z (fun u => if enable z g then
        ClassGate.act (reservedAt p) (mask t z) l u else u)) := by
  cases l with
  | none =>
    rw [emit,fire_bulk]
    split <;> rfl
  | some l => exact fire_fixed sz t β g l z

/-- Every source letter costs precisely one ordinary physical instruction. -/
def translate (g : Option Port) (gs : List Physical) := gs.map (emit g)

theorem translate_size (g : Option Port) (gs : List Physical) :
    (translate g gs).length = gs.length := List.length_map _

theorem translate_ordinary (g : Option Port) (gs : List Physical) :
    ∀ h ∈ translate g gs, h ≠ .ring ∧ legal h := by
  intro h hh
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hh
  cases l <;> simp [emit,legal]

theorem translate_run (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : Option Port) (gs : List Physical) (z : Frame p k r) :
    Assembler.run (fire sz t) β (translate g gs) (put sz z) =
      put sz (onData z (ClassGate.controlPlay (reservedAt p) (mask t z) (enable z g) gs)) := by
  induction gs generalizing z with
  | nil => rfl
  | cons l gs ih =>
    change Assembler.run (fire sz t) β (translate g gs)
      (fire sz t β (emit g l) (put sz z)) = _
    rw [fire_emit,ih]
    simp only [onData,mask_data,enable,ClassGate.controlPlay]

theorem translate_plain (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (gs : List Physical) (z : Frame p k r) :
    Assembler.run (fire sz t) β (translate none gs) (put sz z) =
      put sz (onData z (ClassGate.play (reservedAt p) (mask t z) gs)) := by
  rw [translate_run]
  simp only [onData,ClassGate.controlPlay_eq]
  rfl

/-- The entire old bulk command, including a possible single port control.
    No residual Sweep, ClassGate or abstract mask command in the output. -/
def bulkWord (a : Nat) (g : Option Port) : List Op :=
  translate g (ClassGate.physicalBulk a)

theorem bulk_bound (a : Nat) (g : Option Port) :
    (bulkWord a g).length ≤ 2^17 * (width a)^3 := by
  rw [bulkWord,translate_size]
  exact ClassGate.cubic_bulk_bound a

theorem bulk_ordinary (a : Nat) (g : Option Port) :
    ∀ h ∈ bulkWord a g, h ≠ .ring ∧ legal h :=
  translate_ordinary _ _

theorem bulk_run (sz : b = dim p k r) (ha : 0 < a) (hp : 2*a+5 ≤ p) (t : Taps p k)
    (hf : Free a t) (β : Dye) (g : Option Port) (i : Fin (2^(width a))) (y : State b) :
    Assembler.run (fire (extend sz (width a)) (grow a t)) β (bulkWord a g)
      (pack (i,y)) = pack (i,fire sz t β (.heavy g .bulk) y) := by
  rw [← put_view sz y,pack_eq sz i,bulkWord,translate_run,mask_grow ha,fire_bulk,pack_eq]
  have hu := ClassGate.bulk_simulation ha hp (reservedAt p) (mask t (view sz y))
    (reserved_ok p) (hf.fresh ha _) (Sweep.clockInput (binary i)) (view sz y).data
  rw [show enable (prepend (binary i) (view sz y)) g = enable (view sz y) g from rfl]
  simp only [onData,ClassGate.controlPlay_eq]
  rw [show (prepend (binary i) (view sz y)).data = (view sz y).data from rfl,hu]
  split <;> rfl

/-! The second alphabet also includes each of the 64 separate port-edge
    CNOTs. MaskGate has already expanded a full read into 65 letters. -/

theorem reserved_mask (t : Taps p k) (z : Frame p k r) (i : Cell p) (h : Port)
    (hi : MaskGate.slot i = some h) : mask t z i = z.port h := by
  have he := (MaskGate.slot_some i h).mp hi
  have hn : i.val % 3 ≠ 0 := by omega
  have hu : 2*(i.val/3) + (i.val%3-1) = h.val := by omega
  simp [mask,edge,hn,hu,h.isLt,weight]

theorem port_fire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (h : Port) (z : Frame p k r) :
    fire sz t β (.portEdge h) (put sz z) =
      put sz (onData z (MaskGate.applyOp (mask t z) (.plane (some h)))) := by
  apply ext_wire sz
  intro i
  rw [fire_wire,put_wire]
  cases i with
  | y => rfl
  | tape => rfl
  | cell i hi =>
    by_cases he : MaskGate.slot i = some h
    · have hr : i.val = reserved h := (MaskGate.slot_some i h).mp he
      cases hi
      · simp only [physicalRow,hr,↓reduceIte,onData,PhysicalRing.read,MaskGate.applyOp,he]
        rw [reserved_mask t z i h he]
        exact (low_bits _ _).1.symm
      · simp only [onData,PhysicalRing.read,MaskGate.applyOp,he,↓reduceIte]
        exact (low_bits _ _).2.symm
    · have hr : i.val ≠ reserved h := mt (MaskGate.slot_some i h).mpr he
      cases hi <;> simp only [physicalRow,hr,↓reduceIte,onData,
        PhysicalRing.read,MaskGate.applyOp,he] <;> rfl

def lower : MaskGate.Op → Op
  | .fixed l => emit none (some l)
  | .plane none => emit none none
  | .plane (some h) => .portEdge h

theorem lower_fire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : MaskGate.Op) (z : Frame p k r) :
    fire sz t β (lower g) (put sz z) =
      put sz (onData z (MaskGate.applyOp (mask t z) g)) := by
  cases g with
  | fixed l =>
    rw [lower,fire_emit]
    rfl
  | plane h =>
    cases h with
    | none =>
      have he : MaskGate.reserved p = reservedAt p :=
        funext fun i => MaskGate.reserved_eq i
      rw [lower,fire_emit]
      simp only [onData,MaskGate.none_bulk,he]
      rfl
    | some h => exact port_fire sz t β h z

def lowerWord (gs : List MaskGate.Op) : List Op := gs.map lower

theorem lower_size (gs : List MaskGate.Op) : (lowerWord gs).length = gs.length :=
  List.length_map _

theorem lower_ordinary (gs : List MaskGate.Op) :
    ∀ h ∈ lowerWord gs, h ≠ .ring ∧ legal h := by
  intro h hh
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hh
  rcases g with l|(_|j) <;> simp [lower,emit,legal]

theorem lower_run (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (gs : List MaskGate.Op) (z : Frame p k r) :
    Assembler.run (fire sz t) β (lowerWord gs) (put sz z) =
      put sz (onData z (MaskGate.eval (mask t z) gs)) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    change Assembler.run (fire sz t) β (lowerWord gs)
      (fire sz t β (lower g) (put sz z)) = _
    rw [lower_fire,ih]
    simp only [onData,mask_data,MaskGate.eval]

/-- A single ordinary tail works for every port assignment, tap layout,
    color, suffix, and initial bit string. Its letters do not depend on p. -/
theorem fixup (a : Nat) :
    ∃ gs : List Op, gs.length ≤ 2^37 * (width a)^7 ∧
      (∀ h ∈ gs, h ≠ .ring ∧ legal h) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p k),
        2*a+5 ≤ p → ∀ β x, Assembler.run (fire sz t) β gs x =
          follow a sz t none (Sweep.repairWord a (width a)) x := by
  obtain ⟨gs,hl,he⟩ := MaskGate.repair_physical a
  refine ⟨lowerWord gs,by rw [lower_size]; exact hl,lower_ordinary _,?_⟩
  intro p k r b sz t hp β x
  rw [← put_view sz x,lower_run]
  simp only [follow,view_put,onData,Sweep.controlled_eq,he p hp,
    Sweep.run_repairWord (Nat.le_refl (width a))]
  rfl

/-- Full machine-level exceptional block. Only its leading letter is
    exceptional; neither the address nor the input state selects the tail. -/
theorem select_ring (a : Nat) (ha : 0 < a) :
    ∃ gs : List Op, 1+gs.length ≤ 1 + 2^37 * (width a)^7 ∧
      (∀ h ∈ gs, h ≠ .ring ∧ legal h) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p k),
        2*a+5 ≤ p → Free a t → ∀ β (i : Fin (2^(width a))) (y : State b),
          Assembler.run (fire (extend sz (width a)) (grow a t)) β
            (.ring :: gs) (pack (i,y)) =
          pack (i,if i.val = 0 then fire sz t β .ring y else y) := by
  obtain ⟨gs,hl,ho,he⟩ := fixup a
  refine ⟨gs, Nat.add_le_add_left hl 1, ho, ?_⟩
  intro p k r b sz t hp hf β i y
  let act := fire (extend sz (width a)) (grow a t)
  change Assembler.run act β gs (act β .ring (pack (i,y))) = _
  exact (he _ _ hp _ _).trans (selected_ring sz ha hp t hf β i y)

#print axioms exchange_code
#print axioms input3
#print axioms color_code
#print axioms paint_wire
#print axioms fixed_wire
#print axioms fire_emit
#print axioms translate_size
#print axioms translate_ordinary
#print axioms translate_run
#print axioms bulk_bound
#print axioms bulk_ordinary
#print axioms bulk_run
#print axioms reserved_mask
#print axioms port_fire
#print axioms lower_fire
#print axioms lower_size
#print axioms lower_ordinary
#print axioms lower_run
#check fixup
#check bulk_run
#print axioms fixup
#print axioms select_ring
end ReturnFocus.Phase
