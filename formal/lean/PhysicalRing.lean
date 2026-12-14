import Locality
import Sweep

/-!
Concrete semantics of the special and bulk opcodes of Locality.machine.
All bits of the cube are represented: clocks, ports and V are not constants.
The final repair and patch lists are still Sweep.Cmd, not physical Op lists.
-/
namespace ReturnFocus.PhysicalRing
open ClockCycle
open ReturnFocus.Locality
open ReturnFocus.Bridge
open ReturnFocus.Wiring

variable {p k r b a s : Nat}

structure Frame (p k r : Nat) where
  data : Sweep.Data p
  port : State 64
  clk : State k
  extra : State r

def pick (u : Option Ring.T) (hi : Bool) :=
  if hi then (Ring.encode u).2 else (Ring.encode u).1

def read (z : Frame p k r) : Site p k r → Bool
  | .y j => z.port j
  | .cell i hi => pick (z.data i) hi
  | .tape j => Fin.addCases (motive := fun _ => Bool) z.clk z.extra j

def wire (sz : b = dim p k r) (i : Site p k r) : Fin b := (encode i).cast sz.symm

def put (sz : b = dim p k r) (z : Frame p k r) : State b :=
  fun j => read z (decode p k r (j.cast sz))

def view (sz : b = dim p k r) (x : State b) : Frame p k r where
  data i := Ring.decode (x (wire sz (.cell i false)), x (wire sz (.cell i true)))
  port j := x (wire sz (.y j))
  clk j := x (wire sz (.tape (j.castAdd r)))
  extra j := x (wire sz (.tape (j.natAdd k)))

@[simp] theorem put_wire (sz : b = dim p k r) (z : Frame p k r) (i : Site p k r) :
    put sz z (wire sz i) = read z i := by
  simp [put,wire,decode_encode]

theorem ext_wire (sz : b = dim p k r) {x y : State b}
    (h : ∀ i, x (wire sz i) = y (wire sz i)) : x = y := by
  funext j
  simpa [wire,encode_decode] using h (decode p k r (j.cast sz))

@[simp] theorem view_put (sz : b = dim p k r) (z : Frame p k r) :
    view sz (put sz z) = z := by
  cases z with
  | mk u y c v =>
    simp [view, read, pick, Fin.addCases_left, Fin.addCases_right]
    exact funext fun i => Ring.decode_encode (u i)

@[simp] theorem put_view (sz : b = dim p k r) (x : State b) :
    put sz (view sz x) = x := by
  apply ext_wire sz
  intro i
  rw [put_wire]
  cases i with
  | y h => rfl
  | cell j hi => cases hi <;> simp [read,pick,view,Ring.encode_decode]
  | tape j =>
    cases j using Fin.addCases <;> simp [read,view,Fin.addCases_left,Fin.addCases_right]

/-- Only direct application of the previously defined physical interpreter. -/
noncomputable def fire (sz : b = dim p k r) (t : Taps p k) :=
  (machine sz t (fun g : Op => g)).act

theorem fire_wire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : Op) (z : Frame p k r) (i : Site p k r) :
    fire sz t β g (put sz z) (wire sz i) =
    (physicalRow t β i g).run (fun u => read z (source t i u)) := by
  simp only [fire, machine, Syntax.act, wire, Fin.cast_cast, Fin.cast_refl, id_eq, decode_encode]
  congr 1
  funext u
  exact put_wire sz z (source t i u)

theorem nop (sz : b = dim p k r) (t : Taps p k) (β : Dye) :
    fire sz t β .nop = id := by
  funext x
  rw [← put_view sz x]
  apply ext_wire sz
  intro i
  rw [fire_wire, id_eq, put_wire]
  rfl

/-! The semantic mask has no dependence on the trit data. -/

def weight (z : Frame p k r) : Edge k r → Bool
  | .one => true
  | .reserved h => z.port h
  | .clock j => !(z.clk j)
  | .extra vs => (List.finRange 16).all (fun j =>
    match vs j with | none => true | some v => z.extra v)

def mask (t : Taps p k) (z : Frame p k r) : Sweep.Mask p :=
  fun i => weight z (edge t r i)

def reservedAt (p : Nat) : Sweep.Mask p := fun i =>
  decide (i.val % 3 ≠ 0 ∧ 2*(i.val / 3) + (i.val % 3 - 1) < 64)

theorem reserved_ok (p : Nat) : Sweep.Reserved (reservedAt p) := by
  intro i h hd
  exact (of_decide_eq_true h).1 (Nat.mod_eq_zero_of_dvd hd)

theorem mask_data (t : Taps p k) (z : Frame p k r) (u : Sweep.Data p) :
    mask t {z with data := u} = mask t z := by
  funext i
  unfold mask
  cases edge t r i <;> rfl

theorem weight_read (z : Frame p k r) (e : Edge k r) :
    e.weight (fun j => read z (e.source p j)) = weight z e := by
  cases e with
  | one => rfl
  | reserved => rfl
  | clock j => simp [Edge.weight, Edge.source, read, weight]
  | extra vs =>
    simp only [Edge.weight, weight]
    apply congrArg ((List.finRange 16).all)
    funext j
    cases h : vs j <;> simp [Edge.source,h,read]

def reservedEdge : Edge k r → Bool
  | .reserved _ => true
  | _ => false

theorem reserved_eq (t : Taps p k) (r : Nat) (i : Cell p) :
    reservedEdge (edge t r i) = reservedAt p i := by
  unfold edge reservedAt
  split
  next h => cases t i <;> simp [reservedEdge,h]
  next h =>
    dsimp only
    split <;> simp_all [reservedEdge]

theorem bulk_read (z : Frame p k r) (t : Taps p k) (i : Cell p) :
    (edge t r i).bulk (fun j => read z ((edge t r i).source p j)) =
      Sweep.bulkMask (reservedAt p) (mask t z) i := by
  unfold Sweep.bulkMask mask
  rw [← reserved_eq t r i, ← weight_read z (edge t r i)]
  cases edge t r i <;> rfl

/-! Exactly the word represented by the two physical bits, including
    both dead-symbol cases. Checked by reduction over the four cell bits, mask and output selector. -/

theorem trit_rule (x : State 4) (w hi : Bool) :
    tritBit hi x w =
      pick (Ring.push ⟨w,Ring.decode (x 0,x 1)⟩
        ((Ring.decode (x 2,x 3)).getD Ring.T.z)).sym hi := by
  unfold tritBit
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
    cases w <;> cases hi <;> rfl

def onData (z : Frame p k r) (f : Sweep.Data p → Sweep.Data p) : Frame p k r :=
  {z with data := f z.data}

def ring (t : Taps p k) (z : Frame p k r) :=
  onData z (Sweep.sync (mask t z))

/-- Equality of the whole state, including all non-cell wires. -/
theorem fire_ring (sz : b = dim p k r) (t : Taps p k) (β : Dye) (z : Frame p k r) :
    fire sz t β .ring (put sz z) = put sz (ring t z) := by
  apply ext_wire sz
  intro i
  rw [fire_wire,put_wire]
  cases i with
  | y => rfl
  | tape => rfl
  | cell i hi =>
    let x : State 4 := fun j => read z (source t (.cell i hi) (.pair j))
    change tritBit hi x ((edge t r i).weight
      (fun j => read z ((edge t r i).source p j))) =
      pick (Sweep.sync (mask t z) z.data i) hi
    rw [weight_read,trit_rule]
    have hl : Ring.decode (x 0,x 1) = z.data i := by
      change Ring.decode (Ring.encode (z.data (Sweep.shift i 0))) = z.data i
      rw [Ring.decode_encode,Sweep.shift_zero]
    have hr : Ring.decode (x 2,x 3) = z.data (Sweep.shift i 1) :=
      Ring.decode_encode _
    rw [hl,hr]
    rfl

theorem ring_result (sz : b = dim p k r) (t : Taps p k) (β : Dye) (x : State b) :
    view sz (fire sz t β .ring x) = ring t (view sz x) := by
  have h := fire_ring sz t β (view sz x)
  rw [put_view] at h
  rw [h,view_put]

theorem ring_list (sz : b = dim p k r) (t : Taps p k) (β : Dye) (x : State b)
    (i : Cell p) :
    let z := view sz x
    let z' := view sz (fire sz t β .ring x)
    Sweep.anchor (mask t z') z'.data i = Ring.R (Sweep.anchor (mask t z) z.data i) := by
  rw [ring_result]
  dsimp only [ring,onData]
  rw [mask_data,Sweep.anchor_sync]

def enable (z : Frame p k r) (g : Option Port) :=
  g.isNone || z.port (g.getD 0)

def bulk (t : Taps p k) (z : Frame p k r) :=
  onData z (Sweep.bulk (reservedAt p) (mask t z))

theorem low_bits (u : Option Ring.T) (v : Bool) :
    pick (Sweep.low v u) false = (pick u false ^^ v) ∧
    pick (Sweep.low v u) true = pick u true := by
  simp only [pick,Sweep.low,Ring.encode_decode]
  cases v <;> simp [Ring.bitXor]

/-- Includes both control-free and single-port-controlled bulk. -/
theorem fire_bulk (sz : b = dim p k r) (t : Taps p k) (β : Dye) (z : Frame p k r)
    (g : Option Port) :
    fire sz t β (.heavy g .bulk) (put sz z) =
      put sz (if enable z g then bulk t z else z) := by
  apply ext_wire sz
  intro i
  rw [fire_wire,put_wire]
  cases i with
  | y => split <;> rfl
  | tape => split <;> rfl
  | cell i hi =>
    cases hi
    · change guarded g (pick (z.data i) false) (z.port (g.getD 0))
        (pick (z.data i) false ^^ (edge t r i).bulk
          (fun j => read z ((edge t r i).source p j))) = _
      rw [bulk_read]
      unfold guarded enable
      split
      · exact (low_bits _ _).1.symm
      · rfl
    · split
      · exact (low_bits _ _).2.symm
      · rfl

theorem bulk_result (sz : b = dim p k r) (t : Taps p k) (β : Dye) (x : State b) :
    view sz (fire sz t β (.heavy none .bulk) x) = bulk t (view sz x) := by
  have h := fire_bulk sz t β (view sz x) none
  rw [put_view] at h
  rw [h,view_put]
  rfl

/-! Prepending a clock. Equality with the actual pack operation, not
    merely an equality up to some unspecified permutation of wires. -/

theorem extend (sz : b = dim p k r) (s : Nat) : s+b = dim p (s+k) r := by
  unfold dim at *
  omega

def prepend (x : State s) (z : Frame p k r) : Frame p (s+k) r :=
  ⟨z.data,z.port,Fin.addCases (motive := fun _ => Bool) x z.clk,z.extra⟩

def old (s : Nat) : Site p k r → Site p (s+k) r
  | .y h => .y h
  | .cell i hi => .cell i hi
  | .tape j => .tape ⟨s+j.val,by omega⟩

theorem old_wire (sz : b = dim p k r) (s : Nat) (i : Site p k r) :
    wire (extend sz s) (old s i) = (wire sz i).natAdd s := by
  apply Fin.ext
  cases i <;> simp only [old,wire,encode,Fin.val_cast,Fin.val_natAdd] <;>
    (repeat' split) <;> (try simp only) <;> omega

theorem clock_wire (sz : b = dim p k r) (i : Fin s) :
    wire (extend sz s) (.tape ((i.castAdd k).castAdd r)) = i.castAdd b := by
  apply Fin.ext
  simp [wire,encode, show i.val < s+k by omega]

theorem read_old (x : State s) (z : Frame p k r) (i : Site p k r) :
    read (prepend x z) (old s i) = read z i := by
  cases i with
  | y => rfl
  | cell => rfl
  | tape j =>
    cases j using Fin.addCases with
    | left j =>
      change read (prepend x z) (.tape ((j.natAdd s).castAdd r)) = _
      simp [read,prepend]
    | right j =>
      have e : old s (.tape (j.natAdd k) : Site p k r) = .tape (j.natAdd (s+k)) := by
        simp [old]
        apply Fin.ext
        simp [Nat.add_assoc]
      rw [e]
      simp [read,prepend]

theorem put_prepend (sz : b = dim p k r) (x : State s) (z : Frame p k r) :
    put (extend sz s) (prepend x z) =
      Fin.addCases (motive := fun _ => Bool) x (put sz z) := by
  have tail : (fun j : Fin b => put (extend sz s) (prepend x z) (j.natAdd s)) =
      put sz z := by
    apply ext_wire sz
    intro i
    rw [← old_wire,put_wire,put_wire,read_old]
  funext j
  cases j using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left,← clock_wire sz i,put_wire]
    simp [read,prepend]
  | right j =>
    rw [Fin.addCases_right]
    exact congrFun tail j

theorem pack_eq (sz : b = dim p k r) (i : Fin (2^s)) (z : Frame p k r) :
    pack (i,put sz z) = put (extend sz s) (prepend (binary i) z) :=
  (put_prepend sz (binary i) z).symm

def keep (s : Nat) (t : Taps p k) : Taps p (s+k) :=
  fun i => (t i).map (Fin.natAdd s)

/-- Previous clock wires, Y and V still feed exactly the previous mask. -/
theorem mask_keep (x : State s) (z : Frame p k r) (t : Taps p k) :
    mask (keep s t) (prepend x z) = mask t z := by
  funext i
  unfold mask edge
  split
  · cases h : t i <;> simp [keep,h,weight,prepend]
  · dsimp only
    split <;> rfl

/-! Installation of a clock of width 2·3^a. There is one newly chosen
    slot per selected residue, and old tap wiring is shifted elsewhere. -/

def Hit (a : Nat) (i : Cell p) := ∃ j : Fin (width a), Sweep.phase a i = start a j.val

open Classical in
noncomputable def grow (a : Nat) (t : Taps p k) : Taps p (width a+k) :=
  fun i => if h : Hit a i then some (h.choose.castAdd k) else keep (width a) t i

theorem grow_hit (t : Taps p k) (i : Cell p) (j : Fin (width a))
    (hj : Sweep.phase a i = start a j.val) :
    grow a t i = some (j.castAdd k) := by
  have h : Hit a i := ⟨j,hj⟩
  unfold grow
  rw [dite_eq_left h]
  have he : h.choose = j := Fin.ext
    (Sweep.unique_here h.choose.isLt j.isLt h.choose_spec hj)
  rw [he]

theorem grow_miss (t : Taps p k) (i : Cell p) (h : ¬Hit a i) :
    grow a t i = keep (width a) t i := by
  unfold grow
  rw [dite_eq_right h]

theorem mask_grow (ha : 0 < a) (x : State (width a)) (t : Taps p k) (z : Frame p k r) :
    mask (grow a t) (prepend x z) = Sweep.newMask a (mask t z) (Sweep.clockInput x) := by
  funext i
  by_cases h : Hit a i
  · obtain ⟨j,hj⟩ := h
    rw [Sweep.installed _ _ _ j.isLt hj]
    have hd := Nat.mod_eq_zero_of_dvd (not_reserved ha (Sweep.belongs hj))
    simp [mask,edge,hd,grow_hit t i j hj,weight,prepend,Sweep.clockInput]
  · have hu : ∀ j < width a, Sweep.phase a i ≠ start a j :=
      fun j hj hh => h ⟨⟨j,hj⟩,hh⟩
    rw [Sweep.newMask, Sweep.untouched _ _ _ hu, ← mask_keep x z t]
    simp only [mask,edge,grow_miss t i h]

/-- A wiring condition, independent of the actual values of all bits. -/
def Free (a : Nat) (t : Taps p k) := ∀ i, Hit a i → t i = none

theorem free_of_table (t : Taps p k) (J : ClockSlots k)
    (ht : ∀ i j, t i = some j ↔ Assigned J i j) (ha : ∀ j, J a j = none) :
    Free a t := by
  rintro i ⟨j,hj⟩
  cases eq : t i with
  | none => rfl
  | some u =>
    obtain ⟨d,l,_,tap,h⟩ := (ht i u).mp eq
    obtain ⟨hd,_⟩ := unique_tap l.isLt j.isLt tap (Sweep.belongs hj)
    subst d
    rw [ha] at h
    contradiction

theorem free_initial (a p : Nat) : Free a (fun _ : Cell p => (none : Option (Fin 0))) :=
  fun _ _ => rfl

theorem Free.fresh (ha : 0 < a) {t : Taps p k} (hf : Free a t) (z : Frame p k r) :
    Sweep.Fresh a (mask t z) := by
  intro i j hj h
  have hn := hf i ⟨⟨j,hj⟩,h⟩
  have hd := Nat.mod_eq_zero_of_dvd (not_reserved ha (Sweep.belongs h))
  simp [mask,edge,hd,hn,weight]

theorem Free.kept {d : Nat} {t : Taps p k} (hf : Free d t) (hne : a ≠ d) :
    Free d (grow a t) := by
  intro i h
  have hn : ¬Hit a i := by
    rintro ⟨j,hj⟩
    obtain ⟨l,hl⟩ := h
    exact hne (unique_tap j.isLt l.isLt (Sweep.belongs hj) (Sweep.belongs hl)).1
  rw [grow_miss _ _ hn,keep,hf i h]
  rfl

/-! Connection to the intermediate words. The leading command is the
    actual physical letter. Only the trailing list still needs expansion
    into the finite Op alphabet. -/

def follow (a : Nat) (sz : b = dim p k r) (t : Taps p k) (g : Option Port)
    (cs : List Sweep.Cmd) (x : State b) : State b :=
  let z := view sz x
  put sz (onData z (Sweep.controlled a (reservedAt p) (mask t z) (enable z g) cs))

theorem follow_ring (a : Nat) (sz : b = dim p k r) (t : Taps p k)
    (β : Dye) (z : Frame p k r) :
    follow a sz t none (Sweep.repairWord a (width a)) (fire sz t β .ring (put sz z)) =
      put sz (onData z (Sweep.run a (reservedAt p) (mask t z) (Sweep.ringWord a))) := by
  rw [fire_ring]
  simp only [follow,view_put,ring,onData,mask_data,Sweep.controlled_eq]
  rfl

theorem follow_bulk (a : Nat) (sz : b = dim p k r) (t : Taps p k)
    (β : Dye) (z : Frame p k r) (g : Option Port) :
    follow a sz t g (Sweep.patches a (width a))
        (fire sz t β (.heavy g .bulk) (put sz z)) =
      put sz (if enable z g then
        onData z (Sweep.run a (reservedAt p) (mask t z) (Sweep.bulkWord a)) else z) := by
  rw [fire_bulk]
  cases h : enable z g
  · simp [follow,Sweep.controlled_eq,h,onData]
  · have hs : enable (bulk t z) g = enable z g := rfl
    simp only [follow,view_put,hs,h,↓reduceIte]
    simp only [bulk,onData,mask_data,Sweep.controlled_eq,↓reduceIte]
    rfl

theorem zero_bits (s : Nat) : value s (fun _ => false) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [value,ih]

theorem phase_zero (i : Fin (2^(width a))) :
    Sweep.zero (Sweep.clockInput (binary i)) (width a) = true ↔ i.val = 0 := by
  rw [Sweep.clock_zero]
  have hz : (num (n:=width a) (fun _ => false)).val = 0 := zero_bits _
  constructor
  · intro h
    have he : binary i = (fun _ => false) := funext h
    exact (congrArg Fin.val ((num_binary i).symm.trans (congrArg num he))).trans hz
  · intro h j
    have he : i = num (fun _ => false) := Fin.ext (h.trans hz.symm)
    rw [he,binary_num]

theorem selected_ring (sz : b = dim p k r) (ha : 0 < a) (hp : 2*a+5 ≤ p)
    (t : Taps p k) (hf : Free a t) (β : Dye) (i : Fin (2^(width a))) (y : State b) :
    let sz' := extend sz (width a)
    let t' := grow a t
    follow a sz' t' none (Sweep.repairWord a (width a))
        (fire sz' t' β .ring (pack (i,y))) =
      pack (i,if i.val = 0 then fire sz t β .ring y else y) := by
  dsimp only
  rw [← put_view sz y, pack_eq sz i, follow_ring, mask_grow ha, fire_ring]
  have hu := Sweep.run_ringWord hp (reservedAt p) (mask t (view sz y))
    (hf.fresh ha _) (Sweep.clockInput (binary i)) (view sz y).data
  simp only [phase_zero] at hu
  simp only [onData]
  rw [show (prepend (binary i) (view sz y)).data = (view sz y).data from rfl,hu]
  split <;> rw [pack_eq] <;> rfl

theorem restore_bulk (sz : b = dim p k r) (ha : 0 < a) (t : Taps p k)
    (hf : Free a t) (β : Dye) (g : Option Port) (i : Fin (2^(width a))) (y : State b) :
    let sz' := extend sz (width a)
    let t' := grow a t
    follow a sz' t' g (Sweep.patches a (width a))
        (fire sz' t' β (.heavy g .bulk) (pack (i,y))) =
      pack (i,fire sz t β (.heavy g .bulk) y) := by
  dsimp only
  rw [← put_view sz y,pack_eq sz i,follow_bulk,mask_grow ha,fire_bulk,pack_eq]
  have hu := Sweep.run_bulkWord ha (reservedAt p) (mask t (view sz y))
    (reserved_ok p) (hf.fresh ha _) (Sweep.clockInput (binary i)) (view sz y).data
  rw [show enable (prepend (binary i) (view sz y)) g = enable (view sz y) g from rfl]
  split
  · simp only [onData]
    rw [show (prepend (binary i) (view sz y)).data = (view sz y).data from rfl,hu]
    rfl
  · rfl

#print axioms view_put
#print axioms put_view
#print axioms nop
#print axioms weight_read
#print axioms bulk_read
#print axioms trit_rule
#print axioms fire_ring
#print axioms ring_result
#print axioms ring_list
#print axioms fire_bulk
#print axioms bulk_result
#print axioms old_wire
#print axioms read_old
#print axioms pack_eq
#print axioms mask_keep
#print axioms mask_grow
#print axioms free_of_table
#print axioms Free.fresh
#print axioms Free.kept
#print axioms follow_ring
#print axioms follow_bulk
#print axioms phase_zero
#print axioms selected_ring
#print axioms restore_bulk
end ReturnFocus.PhysicalRing
