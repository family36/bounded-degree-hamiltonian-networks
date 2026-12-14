import Invariant

/-!
Interpret an entire Formula.operate word by a pointwise translation
to Locality.machine. The clock starts at the front of an arbitrary
nonempty tape. Each temporary port is dirty; no port is initialized.
-/
namespace ReturnFocus.FormulaMachine
open ClockCycle Locality PhysicalRing
open Bridge (Dye)
open OpCodes (legal)
open Invariant (Simple simple_lookup)
open scoped Classical
open ClockROM (Ix Tape front negIndex)

variable {p k r b m s : Nat} {z : Port}

/-- Three distinct dirty auxiliaries, also distinct from the output. -/
structure Bank (z : Port) where
  i : Port
  j : Port
  d : Port
  zi : z ≠ i
  zj : z ≠ j
  zd : z ≠ d
  ij : i ≠ j
  id' : i ≠ d
  jd : j ≠ d

def fresh (z : Port) : Bank z :=
  if h : z.val < 3 then
    ⟨3,4,5,by intro e; subst z; contradiction,by intro e; subst z; contradiction,
      by intro e; subst z; contradiction,by decide,by decide,by decide⟩
  else
    ⟨0,1,2,by intro e; subst z; contradiction,by intro e; subst z; contradiction,
      by intro e; subst z; contradiction,by decide,by decide,by decide⟩

def localOp (u : Bank z) (atHead : Bool) : Formula.Gate → Op
  | .swapB => .swap (.y z) (.y u.i)
  | .swapC => .swap (.y z) (.y u.j)
  | .xorB => .cnot (.y z) (.y u.i)
  | .xorC => .cnot (.y z) (.y u.j)
  | .notB => .flip (.y u.i)
  | .notC => .flip (.y u.j)
  | .toAux => .toffoli (.y u.i) (.y u.j) (.y u.d)
  | .applyAux => if atHead then .toffoli .head (.y u.d) (.y z)
      else .cnot (.y u.d) (.y z)

def emit (u : Bank z) : Formula.Op → Op
  | .refl0 => .heavy none (.tapeMirror false)
  | .refl1 => .heavy none (.tapeMirror true)
  | .here g => localOp u true g
  | .constOne g => localOp u false g

theorem ordinary (u : Bank z) (o : Formula.Op) :
    emit u o ≠ .ring ∧ legal (emit u o) := by
  cases o with
  | refl0 | refl1 => simp [emit,legal]
  | here g | constOne g =>
    cases g <;> simp [emit,localOp,legal,u.zi,u.zj,u.zd.symm,u.ij,u.id',u.jd]

theorem word_ordinary (u : Bank z) (W : List Formula.Op) :
    ∀ o ∈ W.map (emit u), o ≠ .ring ∧ legal o := by
  intro o h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact ordinary u g

/-- Exact pullbacks, including the wrap positions. -/
theorem mirror_zero (i : Ix m) : mirror i false = negIndex i := by
  apply Fin.ext
  simp only [mirror,Bool.toNat_false,Nat.add_zero,negIndex]
  split
  next h => simp [h]
  next h => exact Nat.mod_eq_of_lt (by omega)

theorem mirror_one (i : Ix m) : mirror i true = Formula.reflectOne i := by
  apply Fin.ext
  simp only [mirror,Bool.toNat_true,Formula.reflectOne,negIndex]
  by_cases hi : i.val = 0
  · simp only [hi,↓reduceDIte,Fin.val_rev,Fin.val_zero,Nat.sub_zero]
    rw [Nat.add_mod_left]
    split
    next h =>
      have : m = 0 := by omega
      subst m
      rfl
    next h => rw [Nat.mod_eq_of_lt (by omega)]; simp only; omega
  · simp only [hi,↓reduceDIte,Fin.val_rev]
    split
    next h =>
      rw [show m+1+1-i.val = m+1 by omega,Nat.mod_self]; rfl
    next h => rw [Nat.mod_eq_of_lt (by omega)]; simp only; omega

theorem mirror_cast {n : Nat} (e : n = m+1) (i : Ix m) (side : Bool) :
    mirror (i.cast e.symm) side = (mirror i side).cast e.symm := by
  subst n
  rfl

def tape (sz : b = dim p k r) (e : k+r = m+1) (x : State b) : Tape m :=
  fun i => x (wire sz (.tape (i.cast e.symm)))

def regs (sz : b = dim p k r) (u : Bank z) (x : State b) : Formula.Regs :=
  ((x (wire sz (.y z)), x (wire sz (.y u.i)), x (wire sz (.y u.j))),
    x (wire sz (.y u.d)))

def observe (sz : b = dim p k r) (e : k+r = m+1) (u : Bank z) (x : State b) :
    Formula.Machine m := (tape sz e x,regs sz u x)

def outside (u : Bank z) : Site p k r → Prop
  | .cell _ _ => True
  | .y h => z ≠ h ∧ u.i ≠ h ∧ u.j ≠ h ∧ u.d ≠ h
  | .tape _ => False

theorem observe_ext (sz : b = dim p k r) (e : k+r = m+1) (u : Bank z)
    {x y : State b} (h : observe sz e u x = observe sz e u y)
    (ho : ∀ i, outside u i → x (wire sz i) = y (wire sz i)) : x = y := by
  apply ext_wire sz
  intro i
  cases i with
  | cell _ _ => exact ho _ trivial
  | tape j =>
    have hh := congrArg (fun v : Formula.Machine m => v.1 (j.cast e)) h
    simpa only [observe,tape,Fin.cast_cast,Fin.cast_refl,id_eq] using hh
  | y j =>
    by_cases hz : z = j
    · subst j; exact congrArg (fun v : Formula.Machine m => v.2.1.1) h
    by_cases hi : u.i = j
    · subst j; exact congrArg (fun v : Formula.Machine m => v.2.1.2.1) h
    by_cases hj : u.j = j
    · subst j; exact congrArg (fun v : Formula.Machine m => v.2.1.2.2) h
    by_cases hd : u.d = j
    · subst j; exact congrArg (fun v : Formula.Machine m => v.2.2) h
    exact ho (.y j) ⟨hz,hi,hj,hd⟩

private theorem one (sz : b = dim p k r) (t : Taps p k) (β : Dye) (o : Op)
    (x : State b) (i : Site p k r) :
    fire sz t β o x (wire sz i) =
      (physicalRow t β i o).run (fun q => x (wire sz (source t i q))) := by
  simp only [fire,machine,Syntax.act,wire,Fin.cast_cast,Fin.cast_refl,id_eq,decode_encode]
  rfl

theorem one_outside (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (u : Bank z) (o : Formula.Op) (x : State b) (i : Site p k r) (hi : outside u i) :
    fire sz t β (emit u o) x (wire sz i) = x (wire sz i) := by
  rw [one]
  cases i with
  | tape _ => contradiction
  | cell _ _ =>
    cases o with
    | refl0 | refl1 => rfl
    | here g | constOne g =>
      cases g <;> simp [emit,localOp,physicalRow,gate,terminal,Row.run,idle,source]
  | y j =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hi
    cases o with
    | refl0 | refl1 => rfl
    | here g | constOne g =>
      cases g <;> simp [emit,localOp,physicalRow,gate,terminal,Row.run,idle,source,h₀,h₁,h₂,h₃]

theorem tape_mirror (sz : b = dim p k r) (e : k+r = m+1) (t : Taps p k)
    (β : Dye) (x : State b) (side : Bool) :
    tape sz e (fire sz t β (.heavy none (.tapeMirror side)) x) =
      (fun i => tape sz e x (mirror i side)) := by
  funext i
  rw [tape,one,tape,← mirror_cast e]
  cases side <;> rfl

theorem tape_local (sz : b = dim p k r) (e : k+r = m+1) (t : Taps p k)
    (β : Dye) (u : Bank z) (x : State b) (atHead : Bool) (g : Formula.Gate) :
    tape sz e (fire sz t β (localOp u atHead g) x) = tape sz e x := by
  funext i
  cases g <;> cases atHead <;>
    simp [tape,one,localOp,physicalRow,gate,terminal,Row.run,idle,source]

theorem regs_local (sz : b = dim p k r) (e : k+r = m+1) (t : Taps p k)
    (β : Dye) (u : Bank z) (x : State b) (atHead : Bool) (g : Formula.Gate) :
    regs sz u (fire sz t β (localOp u atHead g) x) =
      Formula.gate (if atHead then tape sz e x 0 else true) g (regs sz u x) := by
  have hk : 0 < k+r := by omega
  have hz : (0 : Ix m).cast e.symm = ⟨0,hk⟩ := by apply Fin.ext; rfl
  cases g <;> cases atHead <;>
    simp [regs,one,tape,hz,localOp,physicalRow,gate,terminal,Row.run,idle,source,
      hk,u.zi,u.zi.symm,u.zj,u.zj.symm,u.zd,u.zd.symm,u.ij,u.ij.symm,
      u.id',u.id'.symm,u.jd,u.jd.symm,Formula.gate]

theorem one_observe (sz : b = dim p k r) (e : k+r = m+1) (t : Taps p k)
    (β : Dye) (u : Bank z) (o : Formula.Op) (x : State b) :
    observe sz e u (fire sz t β (emit u o) x) = Formula.invoke o (observe sz e u x) := by
  cases o with
  | refl0 | refl1 =>
    simp only [emit,observe,tape_mirror,mirror_zero,mirror_one,Formula.invoke]
    simp [regs,one,physicalRow,heavyRow,Row.run,idle,source]
  | here g | constOne g =>
    simp only [emit,observe,tape_local,regs_local sz e,Formula.invoke,Bool.false_eq_true,↓reduceIte]

theorem run_observe (sz : b = dim p k r) (e : k+r = m+1) (t : Taps p k)
    (β : Dye) (u : Bank z) (W : List Formula.Op) (x : State b) :
    observe sz e u (Assembler.run (fire sz t) β (W.map (emit u)) x) =
      Formula.operate W (observe sz e u x) := by
  induction W generalizing x with
  | nil => rfl
  | cons o W ih =>
    rw [List.map_cons,Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,ih,
      one_observe,Formula.operate]

theorem run_outside (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (u : Bank z) (W : List Formula.Op) (x : State b) (i : Site p k r) (hi : outside u i) :
    Assembler.run (fire sz t) β (W.map (emit u)) x (wire sz i) = x (wire sz i) := by
  induction W generalizing x with
  | nil => rfl
  | cons o W ih =>
    rw [List.map_cons,Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,ih,
      one_outside _ _ _ _ _ _ _ hi]

private theorem flip_observe (sz : b = dim p k r) (e : k+r = m+1) (t : Taps p k)
    (β : Dye) (u : Bank z) (x : State b) :
    observe sz e u (fire sz t β (.flip (.y z)) x) =
      (tape sz e x, (!(regs sz u x).1.1,(regs sz u x).1.2), (regs sz u x).2) := by
  have ht : tape sz e (fire sz t β (.flip (.y z)) x) = tape sz e x := by
    funext i
    simp [tape,one,physicalRow,gate,terminal,Row.run,idle,source]
  rw [observe,ht]
  simp [regs,one,physicalRow,gate,terminal,Row.run,idle,source,u.zi,u.zj,u.zd]

private theorem flip_outside (sz : b = dim p k r) (t : Taps p k)
    (β : Dye) (u : Bank z) (x : State b) (i : Site p k r) (hi : outside u i) :
    fire sz t β (.flip (.y z)) x (wire sz i) = x (wire sz i) := by
  rw [one]
  cases i with
  | tape _ => contradiction
  | y j =>
    have hj : z ≠ j := hi.1
    simp [physicalRow,gate,terminal,Row.run,idle,source,hj]
  | cell _ _ => simp [physicalRow,gate,terminal,Row.run,idle,source]

/-- The semantic effect holds on the whole cube, including wires outside
    the Formula machine. -/
theorem toggle (sz : b = dim p k r) (e : k+r = m+1) (t : Taps p k) (β : Dye)
    (u : Bank z) (W : List Formula.Op) (x : State b) (q : Bool)
    (h : Formula.operate W (observe sz e u x) =
      (tape sz e x, ((regs sz u x).1.1 ^^ q,(regs sz u x).1.2), (regs sz u x).2)) :
    Assembler.run (fire sz t) β (W.map (emit u)) x =
      if q then fire sz t β (.flip (.y z)) x else x := by
  apply observe_ext sz e u
  · rw [run_observe,h]
    cases q
    · simp [observe,regs]
    · simp [flip_observe,regs]
  · intro i hi
    rw [run_outside _ _ _ _ _ _ _ hi]
    split
    · exact (flip_outside sz t β u x i hi).symm
    · rfl

theorem flip_put (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (x : Frame p k r) :
    fire sz t β (.flip (.y z)) (put sz x) =
      put sz {x with port := fun j => if z = j then !(x.port j) else x.port j} := by
  apply ext_wire sz
  intro i
  rw [fire_wire,put_wire]
  cases i with
  | y j =>
    by_cases hj : z = j <;>
      simp [physicalRow,gate,terminal,Row.run,idle,source,hj,PhysicalRing.read]
  | cell _ _ | tape _ =>
    simp [physicalRow,gate,terminal,Row.run,idle,source,PhysicalRing.read]

theorem flip_pack (sz : b = dim p k r) (t : Taps p (s+k)) (β : Dye)
    (z : Port) (i : Fin (2^s)) (y : State b) :
    fire (extend sz s) t β (.flip (.y z)) (pack (i,y)) =
      pack (i,fire sz (fun _ => none) β (.flip (.y z)) y) := by
  rw [← put_view sz y,pack_eq sz,flip_put,flip_put,pack_eq sz]
  rfl

theorem front_pack (sz : b = dim p k r) (e : s+k+r = m+1) (hn : s ≤ m+1)
    (i : Fin (2^s)) (y : State b) :
    front hn (tape (extend sz s) e (pack (i,y))) = binary i := by
  funext j
  have hj : (⟨j.val,by omega⟩ : Ix m).cast e.symm = (j.castAdd k).castAdd r := by
    apply Fin.ext
    rfl
  rw [front,tape,hj,clock_wire sz]
  simp only [pack,Fin.addCases_left]

/-- One physical letter for each Formula letter. The output port can
    be any of the 64 ports; the list is independent of the entire suffix,
    physical dimensions, tap table, and ROM colours. -/
theorem simple_machine_tight (K a : Nat) {name : Fin (2^(Hierarchy.s a)) → Op}
    (hs : Simple K a name) (g : Op) (z : Port) :
    ∃ w : List Op, w.length ≤ Hierarchy.budget (14+2*K*(K+1)) a ∧
      (∀ u ∈ w, u ≠ .ring ∧ legal u) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p (Hierarchy.s a+k))
        (β : Dye) (i : Fin (2^(Hierarchy.s a))) (y : State b),
        Assembler.run (fire (extend sz (Hierarchy.s a)) t) β w (pack (i,y)) =
          pack (i,if name i = g then fire sz (fun _ => none) β (.flip (.y z)) y else y) := by
  obtain ⟨W,hw,hW⟩ := simple_lookup hs g
  let u := fresh z
  refine ⟨W.map (emit u),by rw [List.length_map]; exact hw,word_ordinary u W,?_⟩
  intro p k r b sz t β i y
  let s := Hierarchy.s a
  let m := s+k+r-1
  have hp : 0 < s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have e : s+k+r = m+1 := by omega
  have hn : s ≤ m+1 := by omega
  let sz' := extend sz s
  let x := pack (i,y)
  let v := regs sz' u x
  obtain ⟨q,hq,het⟩ := hW m hn (tape sz' e x) v.1.1 v.1.2.1 v.1.2.2 v.2
  have haddr : front hn (tape sz' e x) = binary i := front_pack sz e hn i y
  rw [haddr,num_binary] at het
  rw [toggle sz' e t β u W x q hq]
  by_cases h : name i = g
  · rw [ite_eq_left h,ite_eq_left (het.mpr h)]
    exact flip_pack sz t β z i y
  · rw [ite_eq_right h,ite_eq_right (fun hq => h (het.mp hq))]

/-- Same certificate with the coarse dispatch allowance. -/
theorem simple_machine (K a : Nat) {name : Fin (2^(Hierarchy.s a)) → Op}
    (hs : Simple K a name) (g : Op) (z : Port) :
    ∃ w : List Op, w.length ≤ 2^20 * Hierarchy.budget (14+2*K*(K+1)) a ∧
      (∀ u ∈ w, u ≠ .ring ∧ legal u) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p (Hierarchy.s a+k))
        (β : Dye) (i : Fin (2^(Hierarchy.s a))) (y : State b),
        Assembler.run (fire (extend sz (Hierarchy.s a)) t) β w (pack (i,y)) =
          pack (i,if name i = g then fire sz (fun _ => none) β (.flip (.y z)) y else y) := by
  obtain ⟨w,hw,ho,h⟩ := simple_machine_tight K a hs g z
  exact ⟨w,by omega,ho,h⟩

#print axioms ordinary
#print axioms word_ordinary
#print axioms mirror_zero
#print axioms mirror_one
#print axioms observe_ext
#print axioms one_outside
#print axioms tape_mirror
#print axioms regs_local
#print axioms one_observe
#print axioms run_observe
#print axioms run_outside
#print axioms toggle
#print axioms flip_pack
#print axioms front_pack
#print axioms simple_machine_tight
#print axioms simple_machine

end ReturnFocus.FormulaMachine
