import Locality
import Alphabet
import CarryLeaf
import Assembler

/-!
Route position-named NOT, CNOT and Toffoli gates to Locality.machine.
No fresh wires, initialized contents or externally supplied permutations.
The current layout is the base stage: 3^p two-bit sites, 64 ports and r
permanent tape bits. All choices of taps and ROM colours are allowed.
-/

namespace ReturnFocus.Route
open ClockCycle
open Locality
open Bridge (Dye)

abbrev n (p r : Nat) := Carry.size (64+r) (3^p-1)

theorem sz (p r : Nat) : n p r = dim p 0 r := by
  have h : 0 < 3^p := Nat.pow_pos (by decide)
  unfold n Carry.size Carry.rest dim
  omega

abbrev Pos (p r : Nat) := Site p 0 r
abbrev Bits (p r : Nat) := Borrow.State (Pos p r)

variable {p r : Nat} {α δ : Type}

def rename (f : α → δ) : Borrow.Gate α → Borrow.Gate δ
  | .neg a => .neg (f a)
  | .cx a b => .cx (f a) (f b)
  | .ccx a b c => .ccx (f a) (f b) (f c)

def exchange [DecidableEq α] (a b i : α) : α :=
  if a = i then b else if b = i then a else i

@[simp] theorem ex_left [DecidableEq α] (a b : α) : exchange a b a = b := by
  simp [exchange]

@[simp] theorem ex_right [DecidableEq α] (a b : α) : exchange a b b = a := by
  by_cases h : a = b <;> simp [exchange,h]

theorem ex_other [DecidableEq α] {a b i : α} (ha : a ≠ i) (hb : b ≠ i) :
    exchange a b i = i := by simp [exchange,ha,hb]

@[simp] theorem ex_twice [DecidableEq α] (a b i : α) :
    exchange a b (exchange a b i) = i := by
  by_cases ha : a = i
  · subst i; simp
  by_cases hb : b = i
  · subst i; simp
  rw [ex_other ha hb, ex_other ha hb]

theorem ex_ne [DecidableEq α] (a b : α) {i j : α} (h : i ≠ j) :
    exchange a b i ≠ exchange a b j :=
  fun e => h (by simpa only [ex_twice] using congrArg (exchange a b) e)

theorem ex_conj [DecidableEq α] (f g : α → α)
    (h : ∀ i, f (g i) = i) (h' : ∀ i, g (f i) = i) (a b i : α) :
    f (exchange a b (g i)) = exchange (f a) (f b) i := by
  have iff (j : α) : j = g i ↔ f j = i :=
    ⟨fun e => by rw [e,h],fun e => by rw [← e,h']⟩
  simp only [exchange,iff]
  split <;> first | rfl | split <;> first | rfl | exact h i

noncomputable def step (t : Taps p 0) (β : Dye) (op : Op) (x : Bits p r) : Bits p r :=
  fun i => (physicalRow t β i op).run (x ∘ source t i)

noncomputable def play (t : Taps p 0) (β : Dye) : List Op → Bits p r → Bits p r
  | [], x => x
  | g::w, x => play t β w (step t β g x)

theorem play_append (t : Taps p 0) (β : Dye) (u w : List Op) (x : Bits p r) :
    play t β (u ++ w) x = play t β w (play t β u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih => exact ih (step t β g x)

/-- The actual terminal SWAP rows, including the disjoint rows. -/
theorem step_swap (t : Taps p 0) (β : Dye) (a b : Pin) (i j : Pos p r)
    (ha : terminal p 0 r a = some i) (hb : terminal p 0 r b = some j) (x : Bits p r) :
    step t β (.swap a b) x = x ∘ exchange i j := by
  funext d
  by_cases he : i = d
  · subst d
    simp [step,physicalRow,gate,ha,hb,Row.run,source]
  · by_cases hf : j = d
    · subst d
      simp [step,physicalRow,gate,ha,hb,Row.run,source,he]
    · simp [step,physicalRow,gate,ha,hb,Row.run,source,he,hf,idle,ex_other he hf]

def central : Borrow.Gate Port → Op
  | .neg h => .flip (.y h)
  | .cx a h => .cnot (.y a) (.y h)
  | .ccx a b h => .toffoli (.y a) (.y b) (.y h)

theorem step_central (t : Taps p 0) (β : Dye) (g : Borrow.Gate Port) (x : Bits p r) :
    step t β (central g) x = (rename Site.y g).act x := by
  funext i
  cases g with
  | neg h =>
    by_cases he : Site.y h = i
    · subst i
      simp [step,central,physicalRow,gate,Row.run,source,terminal,rename,Borrow.Gate.act,Borrow.flip]
    · simp [step,central,physicalRow,gate,Row.run,source,terminal,rename,Borrow.Gate.act,Borrow.flip,
        idle,he,Ne.symm he]
  | cx a h =>
    by_cases he : Site.y h = i
    · subst i
      simp [step,central,physicalRow,gate,Row.run,source,terminal,rename,Borrow.Gate.act,Borrow.flip]
    · simp [step,central,physicalRow,gate,Row.run,source,terminal,rename,Borrow.Gate.act,Borrow.flip,
        idle,he,Ne.symm he]
  | ccx a b h =>
    by_cases he : Site.y h = i
    · subst i
      simp [step,central,physicalRow,gate,Row.run,source,terminal,rename,Borrow.Gate.act,Borrow.flip]
    · simp [step,central,physicalRow,gate,Row.run,source,terminal,rename,Borrow.Gate.act,Borrow.flip,
        idle,he,Ne.symm he]

/-- False denotes the ring and true the tape. These are the *only*
    four nonlocal operations used by the router. -/
def reflOp (tape side : Bool) : Op :=
  .heavy none (if tape then .tapeMirror side else .ringMirror side)

def reflAt (tape side : Bool) : Pos p r → Pos p r
  | .y h => .y h
  | .cell i hi => .cell (if tape then i else mirror i side) hi
  | .tape i => .tape (if tape then mirror i side else i)

theorem step_refl (t : Taps p 0) (β : Dye) (tape side : Bool) (x : Bits p r) :
    step t β (reflOp tape side) x = x ∘ reflAt tape side := by
  funext i
  cases i <;> cases tape <;> cases side <;> rfl

/-! Exact change of coordinates. Carry stores all ports and V bits first,
then two separate planes for the nonfinal ring cells, finally mate/top.
The physical layout stores interleaved low/high ring bits before the ports. -/

def addr : Pos p r → Fin (n p r)
  | .y h => CarryLeaf.Quad.aux (3^p-1) (h.castAdd r)
  | .tape j => CarryLeaf.Quad.aux (3^p-1) ((j.cast (Nat.zero_add r)).natAdd 64)
  | .cell i hi =>
    if h : i.val < 3^p-1 then
      if hi then CarryLeaf.Quad.hi (64+r) ⟨i.val,h⟩ else CarryLeaf.Quad.lo (64+r) ⟨i.val,h⟩
    else if hi then CarryLeaf.Quad.mate (64+r) (3^p-1) else CarryLeaf.Quad.top (64+r) (3^p-1)

def site (p r : Nat) (j : Fin (n p r)) : Pos p r :=
  if h : j.val < 64 then .y ⟨j.val,h⟩
  else if h : j.val < 64+r then .tape ⟨j.val-64,by omega⟩
  else if h : j.val < 64+r+(3^p-1) then .cell ⟨j.val-(64+r),by omega⟩ false
  else if h : j.val < 64+r+2*(3^p-1) then .cell ⟨j.val-(64+r+(3^p-1)),by omega⟩ true
  else .cell ⟨3^p-1,by have : 0 < 3^p := Nat.pow_pos (by decide); omega⟩
    (decide (j.val = 64+r+2*(3^p-1)))

theorem site_addr (i : Pos p r) : site p r (addr i) = i := by
  cases i with
  | y h => simp [addr,CarryLeaf.Quad.aux,site,h.isLt]
  | tape j =>
    have hj : j.val < r := by have := j.isLt; omega
    simp [addr,CarryLeaf.Quad.aux,site,hj]
  | cell i hi =>
    have hi' : i.val < 3^p := i.isLt
    cases hi <;> by_cases h : i.val < 3^p-1 <;>
      simp only [addr,site,h,↓reduceDIte,Bool.false_eq_true,↓reduceIte,
        CarryLeaf.Quad.lo,CarryLeaf.Quad.hi,CarryLeaf.Quad.top,CarryLeaf.Quad.mate,
        Fin.val_castSucc,Fin.val_castAdd,Fin.val_natAdd,Fin.val_last,Carry.rest] <;>
      (repeat' split) <;> try omega
    all_goals congr 1
    all_goals first | (apply Fin.ext; simp only; omega) | (simp <;> omega)

theorem addr_site (p r : Nat) (j : Fin (n p r)) : addr (site p r j) = j := by
  have hj := j.isLt
  unfold n Carry.size Carry.rest at hj
  apply Fin.ext
  unfold site
  (repeat' split) <;> simp only [addr,Bool.false_eq_true,↓reduceIte] <;> (repeat' split) <;>
    simp only [CarryLeaf.Quad.aux,CarryLeaf.Quad.lo,CarryLeaf.Quad.hi,
      CarryLeaf.Quad.top,CarryLeaf.Quad.mate,Fin.val_castSucc,Fin.val_castAdd,Fin.val_natAdd,
      Fin.val_last,Fin.val_cast,Carry.rest] <;> (try simp_all only [decide_eq_true_eq]) <;> omega

def read (p r : Nat) (x : State (n p r)) : Bits p r :=
  fun i => x ((encode i).cast (sz p r).symm)

def π (p r : Nat) (x : State (n p r)) : State (n p r) :=
  fun j => x (addr (decode p 0 r (j.cast (sz p r))))

def ρ (p r : Nat) (x : State (n p r)) : State (n p r) :=
  fun j => read p r x (site p r j)

theorem π_read (p r : Nat) (x : State (n p r)) (i : Pos p r) :
    π p r x ((encode i).cast (sz p r).symm) = x (addr i) := by
  simp [π,decode_encode]

theorem ρπ (p r : Nat) (x : State (n p r)) : ρ p r (π p r x) = x := by
  funext i
  rw [ρ,read,π_read,addr_site]

theorem πρ (p r : Nat) (x : State (n p r)) : π p r (ρ p r x) = x := by
  funext i
  simp [π,ρ,read,site_addr,encode_decode]

theorem read_step (p r : Nat) (t : Taps p 0) (β : Dye) (g : Op) (x : State (n p r)) :
    read p r ((machine (sz p r) t id).act β g x) = step t β g (read p r x) := by
  funext i
  simp [read, Syntax.act, machine, decode_encode, step, Function.comp_def]

theorem read_run (p r : Nat) (t : Taps p 0) (β : Dye) (w : List Op) (x : State (n p r)) :
    read p r (Assembler.run (machine (sz p r) t id).act β w x) = play t β w (read p r x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,ih,read_step,play]

/-! Pullbacks of literal words in the four reflection opcodes. -/

private theorem mirror_val {d : Nat} (i : Fin d) (side : Bool) (hd : 1 < d) :
    (mirror i side).val =
      if i.val ≤ side.toNat then side.toNat-i.val else d+side.toNat-i.val := by
  have hu := side.toNat_le
  simp only [mirror]
  split
  next h =>
    rw [show d + side.toNat - i.val = d + (side.toNat - i.val) by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  next h => exact Nat.mod_eq_of_lt (by omega)

theorem mirror_twice {d : Nat} (i : Fin d) (side : Bool) : mirror (mirror i side) side = i := by
  apply Fin.ext
  by_cases hd : 1 < d
  · rw [mirror_val _ _ hd,mirror_val _ _ hd]
    have := side.toNat_le
    split <;> split <;> omega
  · have := (mirror (mirror i side) side).isLt
    omega

theorem mirror_next {d : Nat} (i : Fin d) (h : i.val+1 < d) :
    mirror (mirror i false) true = ⟨i.val+1,h⟩ := by
  have hd : 1 < d := by omega
  apply Fin.ext
  rw [mirror_val _ _ hd,mirror_val _ _ hd]
  simp only [Bool.toNat_true,Bool.toNat_false]
  split <;> split <;> omega

@[simp] theorem refl_twice (d e : Bool) (i : Pos p r) :
    reflAt d e (reflAt d e i) = i := by
  cases i <;> cases d <;> simp [reflAt,mirror_twice]

def bump (d : Bool) (i : Pos p r) := reflAt d true (reflAt d false i)
def undo (d : Bool) (i : Pos p r) := reflAt d false (reflAt d true i)

def front (d : Bool) : Nat → Pos p r → Pos p r
  | 0, i => i
  | k+1, i => bump d (front d k i)

def back (d : Bool) : Nat → Pos p r → Pos p r
  | 0, i => i
  | k+1, i => back d k (undo d i)

@[simp] theorem front_back (d : Bool) (k : Nat) (i : Pos p r) :
    front d k (back d k i) = i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [front,back,ih,bump,undo]

@[simp] theorem back_front (d : Bool) (k : Nat) (i : Pos p r) :
    back d k (front d k i) = i := by
  induction k with
  | zero => rfl
  | succ k ih => simp [front,back,bump,undo,ih]

@[simp] theorem front_port (d : Bool) (k : Nat) (h : Port) :
    front d k (.y h : Pos p r) = .y h := by
  induction k with
  | zero => rfl
  | succ k ih => rw [front,ih]; rfl

theorem front_cell (i : Nat) (hi : i < 3^p) (b : Bool) :
    front false i (.cell (residue p 0) b : Pos p r) = .cell ⟨i,hi⟩ b := by
  induction i with
  | zero =>
    have h : residue p 0 = ⟨0,hi⟩ := Fin.ext (Nat.zero_mod _)
    rw [front,h]
  | succ i ih =>
    rw [front,ih (by omega)]
    exact congrArg (fun j => Site.cell j b) (mirror_next ⟨i,by omega⟩ hi)

theorem front_tape (i : Nat) (hi : i < 0+r) (hr : 0 < 0+r) :
    front true i (.tape ⟨0,hr⟩ : Pos p r) = .tape ⟨i,hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [front,ih (by omega)]
    exact congrArg Site.tape (mirror_next ⟨i,by omega⟩ hi)

def advance (d : Bool) : Nat → List Op
  | 0 => []
  | k+1 => reflOp d true :: reflOp d false :: advance d k

def restore (d : Bool) : Nat → List Op
  | 0 => []
  | k+1 => restore d k ++ [reflOp d false,reflOp d true]

theorem play_advance (t : Taps p 0) (β : Dye) (d : Bool) (k : Nat) (x : Bits p r) :
    play t β (advance d k) x = x ∘ front d k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [advance,play,play,step_refl,step_refl,ih]
    rfl

theorem play_restore (t : Taps p 0) (β : Dye) (d : Bool) (k : Nat) (x : Bits p r) :
    play t β (restore d k) x = x ∘ back d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [restore,play_append,ih,play,play,play,step_refl,step_refl]
    rfl

def visit (h : Port) (u : Pin) (d : Bool) (k : Nat) : List Op :=
  advance d k ++ [.swap (.y h) u] ++ restore d k

theorem play_visit (t : Taps p 0) (β : Dye) (h : Port) (u : Pin) (d : Bool) (k : Nat)
    (j : Pos p r) (hj : terminal p 0 r u = some j) (x : Bits p r) :
    play t β (visit h u d k) x = x ∘ exchange (.y h) (front d k j) := by
  rw [visit,play_append,play_append,play_advance,play,play,
    step_swap _ _ _ _ (.y h) j rfl hj,play_restore]
  funext i
  simp only [Function.comp_apply,ex_conj _ _ (front_back d k) (back_front d k),front_port]

def access (h : Port) : Pos p r → List Op
  | .y k => if h = k then [] else [.swap (.y h) (.y k)]
  | .cell i hi => visit h (if hi then .hi else .lo) false i.val
  | .tape j => visit h .head true j.val

theorem access_eq (t : Taps p 0) (β : Dye) (h : Port) (i : Pos p r) (x : Bits p r) :
    play t β (access h i) x = x ∘ exchange (.y h) i := by
  cases i with
  | y k =>
    rw [access]
    split
    next e =>
      subst k
      funext j
      by_cases he : (.y h : Pos p r) = j
      · subst j; simp [play]
      · simp only [play,Function.comp_apply,ex_other he he]
    next => exact step_swap t β (.y h) (.y k) _ _ rfl rfl x
  | cell j hi =>
    have ht : terminal p 0 r (if hi then .hi else .lo) = some (.cell (residue p 0) hi) := by
      cases hi <;> rfl
    rw [access,play_visit _ _ _ _ _ _ _ ht,front_cell j.val j.isLt]
  | tape j =>
    have hr : 0 < 0+r := Nat.zero_lt_of_lt j.isLt
    have ht : terminal p 0 r .head = some (.tape ⟨0,hr⟩) := by
      simp only [terminal,hr,↓reduceDIte]
    rw [access,play_visit _ _ _ _ _ _ _ ht,front_tape j.val j.isLt]

theorem visit_size (h : Port) (u : Pin) (d : Bool) (k : Nat) :
    (visit h u d k).length = 4*k+1 := by
  have ha : (advance d k).length = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [advance,List.length_cons,List.length_cons,ih]; omega
  have hr : (restore d k).length = 2*k := by
    clear ha
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [restore,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  simp only [visit,List.length_append,List.length_cons,List.length_nil,ha,hr]
  omega

theorem access_size (h : Port) (i : Pos p r) :
    (access h i).length ≤ 4*(3^p+r)+1 := by
  cases i with
  | y k =>
    rw [access]
    split
    · exact Nat.zero_le _
    · exact Nat.le_add_left _ _
  | cell j hi =>
    have hj : j.val < 3^p := j.isLt
    rw [access,visit_size]
    omega
  | tape j =>
    have hj := j.isLt
    have hn : 0 < 3^p := Nat.pow_pos (by decide)
    rw [access,visit_size]
    omega

/-- Conjugation by a port exchange automatically tracks any displaced
    control wires, including wires that start in ports 0, 1 or 2. -/
def through (h : Port) (i : Pos p r) (u : List Op) := access h i ++ u ++ access h i

theorem conjugate [DecidableEq α] (f : α → α) (hf : ∀ i, f (f i) = i)
    (g : Borrow.Gate α) (x : Borrow.State α) :
    (g.act (x ∘ f)) ∘ f = (rename f g).act x := by
  funext i
  have iff (j : α) : f i = j ↔ i = f j :=
    ⟨fun h => by rw [← h,hf],fun h => by rw [h,hf]⟩
  cases g <;> simp only [Function.comp_apply, Borrow.Gate.act,Borrow.flip,rename,hf,iff]

theorem through_eq (t : Taps p 0) (β : Dye) (h : Port) (i : Pos p r)
    {u : List Op} {g : Borrow.Gate (Pos p r)}
    (hu : ∀ x, play t β u x = g.act x) (x : Bits p r) :
    play t β (through h i u) x = (rename (exchange (.y h) i) g).act x := by
  rw [through,play_append,play_append,access_eq,hu,access_eq]
  exact conjugate _ (ex_twice _ _) g x

theorem center_eq (t : Taps p 0) (β : Dye) (g : Borrow.Gate Port) (x : Bits p r) :
    play t β [central g] x = (rename Site.y g).act x := step_central t β g x

theorem through_size (h : Port) (i : Pos p r) (u : List Op) :
    (through h i u).length ≤ u.length + 8*(3^p+r)+2 := by
  rw [through,List.length_append,List.length_append]
  have := access_size h i
  omega

/-- Sequentially bring the target and controls to 0,1,2. The arguments
    for later visits are the *current*, not the initial, coordinates. -/
def routeGate : Borrow.Gate (Pos p r) → List Op
  | .neg i => through 0 i [central (.neg 0)]
  | .cx a i =>
    let a' := exchange (.y 0) i a
    through 0 i (through 1 a' [central (.cx 1 0)])
  | .ccx a b i =>
    let a' := exchange (.y 0) i a
    let b' := exchange (.y 1) a' (exchange (.y 0) i b)
    through 0 i (through 1 a' (through 2 b' [central (.ccx 1 2 0)]))

theorem routeGate_eq (t : Taps p 0) (β : Dye) (g : Borrow.Gate (Pos p r))
    (hg : g.Valid) (x : Bits p r) :
    play t β (routeGate g) x = g.act x := by
  have h10 : (.y 1 : Pos p r) ≠ .y 0 := by simp
  have h20 : (.y 2 : Pos p r) ≠ .y 0 := by simp
  have h21 : (.y 2 : Pos p r) ≠ .y 1 := by simp
  cases g with
  | neg i =>
    have e := through_eq t β 0 i (center_eq t β (.neg 0)) x
    simpa only [routeGate,rename,ex_left] using e
  | cx a i =>
    have h : a ≠ i := hg
    let a' := exchange (.y 0) i a
    have ha : a' ≠ .y 0 := by
      simpa only [a',ex_right] using ex_ne (.y 0) i h
    have e := through_eq t β 0 i (through_eq t β 1 a' (center_eq t β (.cx 1 0))) x
    simp only [rename,ex_left,ex_other h10 ha] at e
    simpa only [routeGate,a',ex_twice] using e
  | ccx a b i =>
    change a ≠ b ∧ a ≠ i ∧ b ≠ i at hg
    obtain ⟨hab,hai,hbi⟩ := hg
    let a' := exchange (.y 0) i a
    let b₀ := exchange (.y 0) i b
    let b' := exchange (.y 1) a' b₀
    have ha : a' ≠ .y 0 := by
      simpa only [a',ex_right] using ex_ne (.y 0) i hai
    have hb : b₀ ≠ .y 0 := by
      simpa only [b₀,ex_right] using ex_ne (.y 0) i hbi
    have hba : b₀ ≠ a' := ex_ne (.y 0) i (Ne.symm hab)
    have hb1 : b' ≠ .y 1 := by
      simpa only [b',ex_right] using ex_ne (.y 1) a' hba
    have hb0 : b' ≠ .y 0 := by
      simpa only [b',ex_other h10 ha] using ex_ne (.y 1) a' hb
    have e := through_eq t β 0 i (through_eq t β 1 a' (through_eq t β 2 b'
      (center_eq t β (.ccx 1 2 0)))) x
    simp only [rename,ex_left,ex_other h21 hb1,ex_other h20 hb0,ex_other h10 ha] at e
    simpa only [routeGate,b',b₀,a',ex_twice] using e

theorem routeGate_size (g : Borrow.Gate (Pos p r)) :
    (routeGate g).length ≤ 24*(3^p+r)+7 := by
  have h (i : Pos p r) (h : Port) (w : List Op) (k : Nat) (hw : w.length ≤ k) :
      (through h i w).length ≤ k + 8*(3^p+r)+2 :=
    Nat.le_trans (through_size h i w) (by omega)
  have hw (g : Borrow.Gate Port) : [central g].length ≤ 1 := Nat.le_refl _
  cases g with
  | neg i =>
    exact Nat.le_trans (h i 0 _ _ (hw (.neg 0))) (by omega)
  | cx a i =>
    exact Nat.le_trans (h i 0 _ _ (h (exchange (.y 0) i a) 1 _ _ (hw (.cx 1 0)))) (by omega)
  | ccx a b i =>
    let a' := exchange (.y 0) i a
    let b' := exchange (.y 1) a' (exchange (.y 0) i b)
    exact Nat.le_trans (h i 0 _ _ (h a' 1 _ _ (h b' 2 _ _ (hw (.ccx 1 2 0))))) (by omega)

def lower (p r : Nat) (g : Borrow.Gate (Fin (n p r))) : List Op :=
  routeGate (rename (site p r) g)

theorem lower_size (p r : Nat) (g : Borrow.Gate (Fin (n p r))) :
    (lower p r g).length ≤ 24*(3^p+r)+7 :=
  routeGate_size (rename (site p r) g)

theorem site_valid (p r : Nat) (g : Borrow.Gate (Fin (n p r))) (hg : g.Valid) :
    (rename (site p r) g).Valid := by
  have ne {a b : Fin (n p r)} (h : a ≠ b) : site p r a ≠ site p r b :=
    fun e => h (by simpa only [addr_site] using congrArg addr e)
  cases g with
  | neg _ => trivial
  | cx a i => exact ne hg
  | ccx a b i => exact ⟨ne hg.1,ne hg.2.1,ne hg.2.2⟩

theorem site_act (p r : Nat) (g : Borrow.Gate (Fin (n p r))) (x : State (n p r)) :
    (rename (site p r) g).act (x ∘ addr) = (g.act x) ∘ addr := by
  funext i
  have iff (j : Fin (n p r)) : i = site p r j ↔ addr i = j :=
    ⟨fun e => by rw [e,addr_site],fun e => by rw [← e,site_addr]⟩
  cases g <;> simp only [Function.comp_apply, Borrow.Gate.act,Borrow.flip,rename,iff,addr_site]

theorem read_inj (p r : Nat) : Function.Injective (read p r) := by
  intro x y e
  have h : ρ p r x = ρ p r y := by funext j; rw [ρ,ρ,e]
  simpa only [πρ] using congrArg (π p r) h

theorem read_π (p r : Nat) (x : State (n p r)) :
    read p r (π p r x) = x ∘ addr := funext (π_read p r x)

theorem translation (p r : Nat) (t : Taps p 0) (β : Dye)
    (g : Borrow.Gate (Fin (n p r))) (hg : g.Valid) (x : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (lower p r g) (π p r x) = π p r (g.act x) := by
  apply read_inj
  rw [read_run,read_π,read_π,lower,routeGate_eq _ _ _ (site_valid p r g hg),site_act]

theorem word_translation (p r : Nat) (t : Taps p 0) (β : Dye)
    (w : Borrow.Word (Fin (n p r))) (hw : ∀ g ∈ w, g.Valid) (x : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (w.flatMap (lower p r)) (π p r x) =
      π p r (Borrow.run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    have hg := hw g (by simp)
    have h : ∀ a ∈ w, a.Valid := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    rw [List.flatMap_cons,Assembler.run_append,translation _ _ _ _ g hg,ih h,Borrow.run]

theorem word_size (p r : Nat) (w : Borrow.Word (Fin (n p r))) :
    (w.flatMap (lower p r)).length ≤ w.length * (24*(3^p+r)+7) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons g w ih =>
    have h := lower_size p r g
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem leaf (p r : Nat) (l : Carry.Leaf (64+r) (3^p-1)) :
    ∃ u : List Op, u.length ≤ 2496 * (24*(3^p+r)+7) ∧
      ∀ (t : Taps p 0) (β : Dye) (x : State (n p r)),
        Assembler.run (machine (sz p r) t id).act β u (π p r x) = π p r (l.act x) := by
  have hn : 7 ≤ n p r := by unfold n Carry.size Carry.rest; omega
  obtain ⟨w,hw,hv,he⟩ := CarryLeaf.place_leaf hn l
  refine ⟨w.flatMap (lower p r),Nat.le_trans (word_size _ _ w) (Nat.mul_le_mul_right _ hw),?_⟩
  intro t β x
  rw [word_translation _ _ _ _ _ hv]
  exact congrArg (π p r) (he x)

/-- Syntactic exclusion of extra exceptional letters, not just an equality
    of the resulting permutations. -/
theorem visit_no_ring (h : Port) (u : Pin) (d : Bool) (k : Nat) :
    Op.ring ∉ visit h u d k := by
  have ha (j : Nat) : Op.ring ∉ advance d j := by
    induction j with
    | zero => simp [advance]
    | succ j ih => simp [advance,reflOp,ih]
  have hr (j : Nat) : Op.ring ∉ restore d j := by
    induction j with
    | zero => simp [restore]
    | succ j ih => simp [restore,reflOp,ih]
  simp [visit,ha,hr]

theorem access_no_ring (h : Port) (i : Pos p r) : Op.ring ∉ access h i := by
  cases i with
  | y k => rw [access]; split <;> simp
  | cell _ _ | tape _ => exact visit_no_ring _ _ _ _

theorem lower_no_ring (p r : Nat) (g : Borrow.Gate (Fin (n p r))) :
    Op.ring ∉ lower p r g := by
  cases g <;> simp [lower,rename,routeGate,through,access_no_ring,central]

theorem word_no_ring (p r : Nat) (w : Borrow.Word (Fin (n p r))) :
    Op.ring ∉ w.flatMap (lower p r) := by
  intro h
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp h
  exact lower_no_ring _ _ _ hg

private theorem visit_legal (h : Port) (u : Pin) (d : Bool) (k : Nat)
    (hu : Pin.y h ≠ u) : ∀ g ∈ visit h u d k, OpCodes.legal g := by
  have ha (j : Nat) : ∀ g ∈ advance d j, OpCodes.legal g := by
    induction j with
    | zero => simp [advance]
    | succ j ih =>
      simp only [advance,List.forall_mem_cons]
      exact ⟨trivial,trivial,ih⟩
  have hr (j : Nat) : ∀ g ∈ restore d j, OpCodes.legal g := by
    induction j with
    | zero => simp [restore]
    | succ j ih =>
      simp only [restore,List.forall_mem_append,List.forall_mem_cons]
      exact ⟨ih,trivial,trivial,by simp⟩
  simp only [visit,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨ha k,hu⟩,hr k⟩

theorem access_legal (h : Port) (i : Pos p r) :
    ∀ g ∈ access h i, OpCodes.legal g := by
  cases i with
  | y k =>
    rw [access]
    split
    next => simp
    next hne => simp [OpCodes.legal,hne]
  | cell j hi => exact visit_legal _ _ _ _ (by cases hi <;> simp)
  | tape j => exact visit_legal _ _ _ _ (by simp)

theorem lower_ordinary (p r : Nat) (g : Borrow.Gate (Fin (n p r))) :
    ∀ a ∈ lower p r g, a ≠ .ring ∧ OpCodes.legal a := by
  have h : ∀ a ∈ lower p r g, OpCodes.legal a := by
    cases g <;> simp only [lower,rename,routeGate,through,List.forall_mem_append,
      List.forall_mem_singleton,central]
    all_goals repeat' first | apply And.intro | exact access_legal _ _ | simp [OpCodes.legal]
  intro a ha
  exact ⟨fun e => lower_no_ring p r g (e ▸ ha),h a ha⟩

theorem word_ordinary (p r : Nat) (w : Borrow.Word (Fin (n p r))) :
    ∀ a ∈ w.flatMap (lower p r), a ≠ .ring ∧ OpCodes.legal a := by
  intro a ha
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp ha
  exact lower_ordinary p r g a hg

theorem leaf_ordinary (p r : Nat) (l : Carry.Leaf (64+r) (3^p-1)) :
    ∃ u : List Op, u.length ≤ 2496 * (24*(3^p+r)+7) ∧
      (∀ g ∈ u, g ≠ .ring ∧ OpCodes.legal g) ∧
      ∀ (t : Taps p 0) (β : Dye) (x : State (n p r)),
        Assembler.run (machine (sz p r) t id).act β u (π p r x) = π p r (l.act x) := by
  have hn : 7 ≤ n p r := by unfold n Carry.size Carry.rest; omega
  obtain ⟨w,hw,hv,he⟩ := CarryLeaf.place_leaf hn l
  refine ⟨w.flatMap (lower p r),Nat.le_trans (word_size _ _ w) (Nat.mul_le_mul_right _ hw),
    word_ordinary p r w,?_⟩
  intro t β x
  rw [word_translation _ _ _ _ _ hv]
  exact congrArg (π p r) (he x)

theorem complete (p r : Nat) :
    ∃ u : List Op, Op.ring ∉ u ∧
      u.length ≤ 2496 * Carry.carryBudget (64+r) (3^p-1) * (24*(3^p+r)+7) ∧
      ∀ (t : Taps p 0) (β : Dye) (x : State (n p r)),
        Assembler.run (machine (sz p r) t id).act β u (π p r x) =
          π p r (Carry.complete (64+r) (3^p-1) x) := by
  have hn : 7 ≤ n p r := by unfold n Carry.size Carry.rest; omega
  obtain ⟨w,hw,hv,he⟩ := CarryLeaf.complete _ _ hn
  refine ⟨w.flatMap (lower p r),word_no_ring p r w,
    Nat.le_trans (word_size _ _ w) (Nat.mul_le_mul_right _ hw),?_⟩
  intro t β x
  rw [word_translation _ _ _ _ _ hv]
  exact congrArg (π p r) (he x)

#print axioms step_swap
#print axioms step_central
#print axioms step_refl
#print axioms π_read
#print axioms ρπ
#print axioms πρ
#print axioms read_run
#print axioms mirror_twice
#print axioms mirror_next
#print axioms access_eq
#print axioms access_size
#print axioms routeGate_eq
#print axioms lower_size
#print axioms translation
#print axioms word_translation
#print axioms word_size
#print axioms word_no_ring
#print axioms lower_ordinary
#print axioms word_ordinary
#print axioms leaf_ordinary
#print axioms leaf
#print axioms complete

end ReturnFocus.Route
