import PhysicalRing
import Route

/-!
Conjugacy of the *actual* initial .ring instruction with the ring
component of Carry.schedule, using the same bit relabeling as Route.
The mask assignment is proved, not a premise.
-/
namespace ReturnFocus.SeedRing
open ClockCycle
open ReturnFocus.Locality
open ReturnFocus.PhysicalRing
open ReturnFocus.Bridge

abbrev Input (p r : Nat) := Carry.Data (64+r) (3^p-1)
variable {p r : Nat}

def frame (d : Input p r) : Frame p 0 r where
  data i :=
    if h : i.val < 3^p-1 then Ring.decode (d.rows ⟨i.val,h⟩)
    else Ring.decode (d.top,d.mate)
  port h := d.aux (h.castAdd r)
  clk := Fin.elim0
  extra v := d.aux (v.natAdd 64)

theorem route_pack (d : Input p r) :
    Route.π p r (Carry.pack d) = put (Route.sz p r) (frame d) := by
  apply ext_wire (Route.sz p r)
  intro i
  rw [put_wire]
  unfold wire
  rw [Route.π_read]
  cases i with
  | y h => exact CarryLeaf.Quad.aux_get d _
  | tape j =>
    cases j using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j =>
      have he : (j.natAdd 0).cast (Nat.zero_add r) = j := by
        apply Fin.ext
        simp
      simp only [Route.addr,CarryLeaf.Quad.aux_get,he,PhysicalRing.read,Fin.addCases_right]
      rfl
  | cell i hi =>
    by_cases h : i.val < 3^p-1
    · cases hi <;> simp [Route.addr,frame,h,PhysicalRing.read,pick,Ring.encode_decode,
        CarryLeaf.Quad.lo_get,CarryLeaf.Quad.hi_get]
    · cases hi <;> simp [Route.addr,frame,h,PhysicalRing.read,pick,Ring.encode_decode,
        CarryLeaf.Quad.top_get,CarryLeaf.Quad.mate_get]

def number (i : Nat) := 2 * (i / 3) + (i % 3 - 1)

theorem edge_iff (x i : Nat) :
    Carry.edge x = i ↔ i % 3 ≠ 0 ∧ Carry.group x = number i := by
  unfold Carry.edge number
  omega

theorem port_iff (d : Input p r) (u : Nat) (hu : u < 64) :
    weight (frame d) (.reserved ⟨u,hu⟩) = true ↔
      ∀ x : Fin (64+r), Carry.group x.val = u → d.aux x = true := by
  change d.aux ((⟨u,hu⟩ : Port).castAdd r) = true ↔ _
  constructor
  · intro h x he
    unfold Carry.group at he
    have hx : x = (⟨u,hu⟩ : Port).castAdd r := by
      apply Fin.ext
      simp only [Fin.val_castAdd]
      split at he <;> omega
    rw [hx,h]
  · intro h
    exact h _ (by simp [Carry.group,hu])

theorem suffix_iff (d : Input p r) (u : Nat) (hu : ¬u < 64) :
    weight (frame d) (.extra (suffixSlot r u)) = true ↔
      ∀ x : Fin (64+r), Carry.group x.val = u → d.aux x = true := by
  simp only [weight,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro h x he
    have hx : 64 ≤ x.val := by
      unfold Carry.group at he
      split at he <;> omega
    have hq : 64 + (x.val-64)/16 = u := by
      simpa [Carry.group,Nat.not_lt.mpr hx] using he
    let j : Fin 16 := ⟨(x.val-64)%16, Nat.mod_lt _ (by decide)⟩
    have hj : j.val = (x.val-64)%16 := rfl
    have hv : 16 * (u-64) + j.val = x.val-64 := by omega
    let v : Fin r := ⟨x.val-64,by omega⟩
    have heq : suffixSlot r u j = some v := by
      have hl : x.val-64 < r := v.isLt
      simp [suffixSlot,hv,hl,v]
    have hg := h j
    rw [heq] at hg
    change d.aux (v.natAdd 64) = true at hg
    have he' : v.natAdd 64 = x := by
      apply Fin.ext
      simp only [Fin.val_natAdd,v]
      omega
    rw [he'] at hg
    exact hg
  · intro h j
    dsimp only [suffixSlot]
    by_cases hv : 16*(u-64) + j.val < r
    · rw [dite_eq_left hv]
      let v : Fin r := ⟨16 * (u-64) + j.val,hv⟩
      change d.aux (v.natAdd 64) = true
      apply h
      simp only [Carry.group,Fin.val_natAdd,v]
      split <;> omega
    · rw [dite_eq_right hv]

theorem mask_all (d : Input p r) (t : Taps p 0) (i : Cell p) :
    mask t (frame d) i = true ↔
      ∀ x : Fin (64+r), Carry.edge x.val = i.val → d.aux x = true := by
  simp only [edge_iff]
  unfold mask Locality.edge
  split
  next h =>
    have ht : t i = none := by
      cases ht : t i with
      | none => rfl
      | some j => exact Fin.elim0 j
    simp [ht,weight,h]
  next h =>
    simp only [ne_eq,h,not_false_eq_true,true_and]
    split
    next hu => exact port_iff d _ hu
    next hu => exact suffix_iff d _ hu

theorem mask_entry (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (d : Input p r) (t : Taps p 0) (i : Cell p) (j : Fin (3^p-1+1))
    (he : i.val = j.val) :
    mask t (frame d) i = Carry.tap (Carry.baseAssign p r hr hc) d.aux j := by
  have h : mask t (frame d) i = true ↔
      Carry.tap (Carry.baseAssign p r hr hc) d.aux j = true := by
    rw [mask_all,Carry.tap,decide_eq_true_eq]
    simp only [Carry.baseAssign,Fin.ext_iff,he]
  cases hm : mask t (frame d) i <;>
    cases ht : Carry.tap (Carry.baseAssign p r hr hc) d.aux j <;> simp_all

def last (p : Nat) : Cell p :=
  ⟨3^p-1,by have : 0 < 3^p := Nat.pow_pos (by decide); omega⟩

def row (i : Fin (3^p-1)) : Cell p := ⟨i.val,by omega⟩

theorem block_ofFn (w : Sweep.Mask p) (u : Sweep.Data p) (n : Nat) (i : Cell p) :
    Sweep.block w u n i =
      List.ofFn (fun j : Fin n => Sweep.cell w u (Sweep.shift i j.val)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Sweep.block,List.ofFn_succ,ih]
    simp [Sweep.shift_add,Nat.add_comm]

theorem block_last (w : Sweep.Mask p) (u : Sweep.Data p) :
    (Sweep.anchor w u (last p)).1 = List.ofFn (fun j => Sweep.cell w u (row j)) := by
  have hn : 0 < 3^p := Nat.pow_pos (by decide)
  unfold Sweep.anchor
  simp only [block_ofFn,Sweep.shift_add]
  apply congrArg List.ofFn
  funext j
  have he : Sweep.shift (last p) (1+j.val) = row j := by
    apply Fin.ext
    have hj : j.val < 3^p := by omega
    simp only [Sweep.shift,last,row]
    rw [show 3^p-1+(1+j.val) = j.val+3^p by omega, Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  rw [he]

theorem frame_row (d : Input p r) (i : Fin (3^p-1)) :
    (frame d).data (row i) = Ring.decode (d.rows i) := by
  simp [frame,row,i.isLt]

theorem frame_last (d : Input p r) :
    (frame d).data (last p) = Ring.decode (d.top,d.mate) := by
  simp [frame,last]

theorem anchor_raw (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (d : Input p r) (t : Taps p 0) :
    Sweep.anchor (mask t (frame d)) (frame d).data (last p) =
      Carry.raw (Carry.baseAssign p r hr hc) d := by
  apply Prod.ext
  · rw [block_last]
    change List.ofFn _ = List.ofFn (Carry.cell _ _)
    apply congrArg List.ofFn
    funext i
    unfold Sweep.cell Carry.cell
    rw [frame_row,mask_entry hr hc d t _ i.castSucc rfl]
  · change Sweep.cell _ _ (last p) =
      (⟨Carry.tap (Carry.baseAssign p r hr hc) d.aux (Fin.last _),
        Ring.decode (d.top,d.mate)⟩ : Ring.Cell)
    unfold Sweep.cell
    rw [frame_last,mask_entry hr hc d t _ (Fin.last _) rfl]

theorem project_frame (d : Input p r) (w : Sweep.Mask p) (u : Sweep.Data p) :
    frame (p:=p) (r:=r) (Carry.project d.aux (Sweep.anchor w u (last p))) =
      { frame d with data := u } := by
  have hd : (frame (p:=p) (r:=r) (Carry.project d.aux
      (Sweep.anchor w u (last p)))).data = u := by
    funext i
    by_cases hi : i.val < 3^p-1
    · have he : row (p:=p) ⟨i.val,hi⟩ = i := rfl
      simp only [frame,hi,dite_true,Carry.project,Carry.readRow,block_last,
        List.getElem?_ofFn,Option.getD_some,Sweep.cell,Ring.decode_encode]
      exact congrArg u he
    · have he : i = last p := by
        apply Fin.ext
        have : i.val < 3^p := i.isLt
        simp only [last]
        omega
      rw [he,frame_last]
      change Ring.decode (Ring.encode (u (last p))) = u (last p)
      exact Ring.decode_encode _
  exact congrArg (fun v => { frame d with data := v }) hd

theorem ring_lift (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (t : Taps p 0) (d : Input p r) :
    PhysicalRing.ring t (frame d) =
      frame (Carry.lift (Carry.baseAssign p r hr hc) Ring.R d) := by
  unfold Carry.lift
  rw [← anchor_raw hr hc d t, ← Sweep.anchor_sync, project_frame]
  rfl

/-- The same relabeling π as in the elementary-gate routing proof. -/
theorem seed_ring (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (t : Taps p 0) (β : Dye) (x : State (Route.n p r)) :
    (machine (Route.sz p r) t id).act β .ring (Route.π p r x) =
      Route.π p r (Carry.wires (Carry.baseAssign p r hr hc) Ring.R x) := by
  change fire (Route.sz p r) t β .ring (Route.π p r x) = _
  rw [← Carry.pack_unpack (k:=64+r) (m:=3^p-1) x,Carry.wires,Carry.unpack_pack,
      route_pack,route_pack,fire_ring,ring_lift hr hc]

theorem seed_piece (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (t : Taps p 0) (β : Dye) (x : State (Route.n p r)) :
    Assembler.run (machine (Route.sz p r) t id).act β [.ring] (Route.π p r x) =
      Route.π p r (Assembler.Macro.eval (Carry.baseAssign p r hr hc) .ring x) :=
  seed_ring hr hc t β x

#print axioms route_pack
#print axioms port_iff
#print axioms suffix_iff
#print axioms mask_entry
#print axioms anchor_raw
#print axioms project_frame
#print axioms ring_lift
#check seed_ring
#print axioms seed_ring
#print axioms seed_piece
end ReturnFocus.SeedRing
