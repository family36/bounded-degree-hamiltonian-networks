import BridgeSeedRange

/- At a single clock no later tap table is needed. Give cell i the
   conjunction of auxiliary wires 16i through 16i+15 in range. Keep
   the original interpretation of every ordinary instruction. -/
namespace ReturnFocus.BridgeSeed
open ClockCycle Locality Bridge PhysicalRing SeedLower
open ShearIndex (Assign)
open SeedRing (Input frame last row)
open scoped Classical
variable {p r : Nat}

def grouped (cap : 64+r ≤ 16*3^p) : Assign p r :=
  fun j => ⟨j.val/16, by have : 0 < 3^p := Nat.pow_pos (by decide); omega⟩

def lane (r i : Nat) (j : Fin 16) : Fin (64+r) :=
  if h : 16*i+j.val < 64+r then ⟨16*i+j.val,h⟩ else ⟨0,by omega⟩

def inputs (r : Nat) (i : Cell p) (j : Fin 16) : Fin (Route.n p r) :=
  wire (Route.sz p r) (Route.site p r (CarryLeaf.Quad.aux (3^p-1) (lane r i.val j)))

def maskAt (x : State (Route.n p r)) (i : Cell p) :=
  (List.finRange 16).all (fun j =>
    if 16*i.val+j.val < 64+r then x (inputs r i j) else true)

theorem read_lane (d : Input p r) (i : Cell p) (j : Fin 16) :
    put (Route.sz p r) (frame d) (inputs r i j) = d.aux (lane r i.val j) := by
  rw [← SeedRing.route_pack,inputs,wire,Route.π_read,Route.addr_site]
  exact CarryLeaf.Quad.aux_get d _

theorem assigned (cap : 64+r ≤ 16*3^p) (d : Input p r)
    (i : Cell p) (u : Fin (3^p-1+1)) (hu : i.val = u.val) :
    maskAt (put (Route.sz p r) (frame d)) i =
      Carry.tap (grouped cap) d.aux u := by
  apply Bool.eq_iff_iff.mpr
  rw [maskAt,List.all_eq_true,Carry.tap,decide_eq_true_eq]
  constructor
  · intro h x hx
    change (⟨x.val/16,_⟩ : Fin (3^p-1+1)) = u at hx
    have hw : x.val/16 = u.val := congrArg Fin.val hx
    let j : Fin 16 := ⟨x.val%16,Nat.mod_lt _ (by decide)⟩
    have hj : j.val = x.val%16 := rfl
    have hi : 16*i.val+j.val < 64+r := by omega
    have he : lane r i.val j = x := by
      rw [lane,dite_eq_left hi]
      apply Fin.ext
      dsimp only
      omega
    have hh := h j (List.mem_finRange j)
    rwa [ite_eq_left hi,read_lane,he] at hh
  · intro h j _
    by_cases hi : 16*i.val+j.val < 64+r
    · rw [ite_eq_left hi,read_lane]
      apply h
      apply Fin.ext
      rw [grouped,lane,dite_eq_left hi]
      dsimp only
      omega
    · rw [ite_eq_right hi]

theorem anchor (cap : 64+r ≤ 16*3^p) (d : Input p r) :
    Sweep.anchor (maskAt (put (Route.sz p r) (frame d))) (frame d).data (last p) =
      Carry.raw (grouped cap) d := by
  apply Prod.ext
  · rw [SeedRing.block_last]
    change List.ofFn _ = List.ofFn (Carry.cell _ _)
    apply congrArg List.ofFn
    funext i
    unfold Sweep.cell Carry.cell
    rw [SeedRing.frame_row,assigned cap d _ i.castSucc rfl]
  · change Sweep.cell _ _ (last p) =
      (⟨Carry.tap (grouped cap) d.aux (Fin.last _),Ring.decode (d.top,d.mate)⟩ : Ring.Cell)
    unfold Sweep.cell
    rw [SeedRing.frame_last,assigned cap d _ (Fin.last _) rfl]

def pulse (p r : Nat) (x : State (Route.n p r)) : State (Route.n p r) :=
  put (Route.sz p r) (onData (view (Route.sz p r) x) (Sweep.sync (maskAt x)))

theorem pulse_eq (cap : 64+r ≤ 16*3^p) (x : State (Route.n p r)) :
    pulse p r (Route.π p r x) = Route.π p r (Carry.wires (grouped cap) Ring.R x) := by
  rw [← Carry.pack_unpack (k:=64+r) (m:=3^p-1) x,Carry.wires,Carry.unpack_pack,
    SeedRing.route_pack,SeedRing.route_pack,pulse,view_put,Carry.lift,← anchor cap,
    ← Sweep.anchor_sync,SeedRing.project_frame]
  rfl

noncomputable def machineAct (p r : Nat) : Assembler.Act Op (Route.n p r) :=
  fun β g => if g = .ring then pulse p r else hardware p r β g

theorem compatible (cap : 64+r ≤ 16*3^p) : Compatible (grouped cap) (machineAct p r) := by
  constructor
  · intro β g hg
    exact ite_eq_right hg
  · intro β x
    rw [machineAct,ite_eq_left rfl,pulse_eq cap]

theorem pulse_degree (p r : Nat) : Degree (pulse p r) 20 := by
  let sz := Route.sz p r
  intro j
  have e : j = wire sz (decode p 0 r (j.cast sz)) := by simp [wire,encode_decode]
  rw [e]
  generalize decode p 0 r (j.cast sz) = site
  cases site with
  | y z =>
    refine ⟨[wire sz (.y z)], by simp, ?_⟩
    intro x y h
    dsimp only
    rw [pulse,pulse,put_wire,put_wire]
    exact h _ List.mem_cons_self
  | tape z =>
    refine ⟨[wire sz (.tape z)], by simp, ?_⟩
    intro x y h
    have same (x : State (Route.n p r)) : pulse p r x (wire sz (.tape z)) =
        x (wire sz (.tape z)) := by
      rw [pulse,put_wire]
      change read (view sz x) (.tape z) = _
      rw [← put_wire sz,put_view]
    dsimp only
    rw [same,same]
    exact h _ List.mem_cons_self
  | cell i hi =>
    let u := Sweep.shift i 1
    let f := fun (v : Cell p) (b : Bool) => wire sz (.cell v b)
    let l := (List.finRange 16).map (inputs r i)
    refine ⟨f i false :: f i true :: f u false :: f u true :: l, ?_, ?_⟩
    · simp [l]
    intro x y h
    have h0 := h (f i false) List.mem_cons_self
    have h1 := h (f i true) (by simp)
    have h2 := h (f u false) (by simp)
    have h3 := h (f u true) (by simp)
    have hx : (view sz x).data i = (view sz y).data i :=
      congrArg Ring.decode (Prod.ext h0 h1)
    have hu : (view sz x).data u = (view sz y).data u :=
      congrArg Ring.decode (Prod.ext h2 h3)
    have hmask : maskAt x i = maskAt y i := by
      unfold maskAt
      apply congrArg ((List.finRange 16).all)
      funext v
      have hi : inputs r i v ∈ l := List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩
      rw [h _ (by simp [hi] : inputs r i v ∈ f i false :: f i true :: f u false :: f u true :: l)]
    dsimp only
    rw [pulse,pulse,put_wire,put_wire]
    change pick (Ring.push ⟨maskAt x i,(view sz x).data i⟩
        (((view sz x).data u).getD Ring.T.z)).sym hi =
      pick (Ring.push ⟨maskAt y i,(view sz y).data i⟩
        (((view sz y).data u).getD Ring.T.z)).sym hi
    rw [hx,hu,hmask]

#check compatible
#check pulse_degree
#print axioms compatible
#print axioms pulse_degree
end ReturnFocus.BridgeSeed

