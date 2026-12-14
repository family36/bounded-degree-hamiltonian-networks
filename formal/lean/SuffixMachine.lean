import PrefixMachine

/-!
Conditional old tape reflections on the actual Locality.machine.
All four letters are controlled by the same port z. The only scratch
is one other 64-bank port whose initial value is arbitrary.
-/

namespace ReturnFocus.SuffixMachine
open ClockCycle
open Locality
open PhysicalRing
open Bridge (Dye)
open OpCodes (legal)
open PrefixMachine (tape ports one)

variable {p k r b s : Nat}

def spare (z : Port) : Port := if z = 0 then 1 else 0

theorem ne_spare (z : Port) : z ≠ spare z := by
  unfold spare
  by_cases h : z = 0 <;> simp [h]

def emit (z : Port) : Suffix.Gate → Op
  | .jZero => .heavy (some z) (.tapeMirror false)
  | .jOne => .heavy (some z) (.tapeMirror true)
  | .toHead => .toffoli (.y z) (.y (spare z)) .head
  | .toPort => .toffoli (.y z) .head (.y (spare z))

theorem ordinary (z : Port) (g : Suffix.Gate) :
    emit z g ≠ .ring ∧ legal (emit z g) := by
  cases g <;> simp [emit,legal,ne_spare]

def word (s old : Nat) (z : Port) (side : Bool) : List Op :=
  (Suffix.compile side s old).map (emit z)

theorem word_size (s old : Nat) (z : Port) (side : Bool) :
    (word s old z side).length ≤ s*s + 43*s + 7 := by
  rw [word,List.length_map]
  exact Suffix.compile_length _ _ _

theorem word_budget (s old : Nat) (z : Port) (side : Bool) (hs : 1 ≤ s) :
    (word s old z side).length ≤ 2^7*s^2 := by
  rw [word,List.length_map]
  exact Suffix.compile_budget _ _ _ hs

theorem word_ordinary (s old : Nat) (z : Port) (side : Bool) :
    ∀ g ∈ word s old z side, g ≠ Op.ring ∧ legal g := by
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact ordinary z a

def hw (sz : b = dim p k r) (z : Port) (x : State b) : Bool × Suffix.Data :=
  (ports sz x z,ports sz x (spare z),List.ofFn (tape sz x))

def outside (z : Port) : Site p k r → Prop
  | .y i => i ≠ spare z
  | .cell _ _ => True
  | .tape _ => False

theorem hw_ext (sz : b = dim p k r) (z : Port) {x y : State b}
    (h : hw sz z x = hw sz z y)
    (ho : ∀ i, outside z i → x (wire sz i) = y (wire sz i)) : x = y := by
  apply ext_wire sz
  intro i
  cases i with
  | cell i hi => exact ho _ trivial
  | y j =>
    by_cases he : j = spare z
    · subst j; exact congrArg (fun v : Bool × Suffix.Data => v.2.1) h
    · exact ho (.y j) he
  | tape j =>
    have hh : List.ofFn (tape sz x) = List.ofFn (tape sz y) :=
      congrArg (fun v : Bool × Suffix.Data => v.2.2) h
    have he := congrArg (fun l : List Bool => l[j.val]?) hh
    simpa only [List.getElem?_ofFn,j.isLt,↓reduceDIte,Option.some.injEq,tape] using he

theorem one_outside (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (g : Suffix.Gate) (x : State b) (i : Site p k r) (hi : outside z i) :
    fire sz t β (emit z g) x (wire sz i) = x (wire sz i) := by
  rw [one]
  cases i with
  | tape _ => contradiction
  | cell _ _ => cases g <;> simp [emit,physicalRow,heavyRow,gate,terminal,Row.run,idle,source]
  | y j =>
    have hn : spare z ≠ j := Ne.symm hi
    cases g <;> simp [emit,physicalRow,heavyRow,gate,terminal,Row.run,idle,source,hn]

/-- The old controlled letter reads its own port and touches no non-tape wire.
    This includes the case k+r=0, without a nonempty-tape assumption. -/
theorem old_port (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (side : Bool) (x : State b) (j : Port) :
    ports sz (fire sz t β (.heavy (some z) (.tapeMirror side)) x) j = ports sz x j := by
  rw [ports,one]
  rfl

theorem old_cell (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (side : Bool) (x : State b) (i : Cell p) (hi : Bool) :
    fire sz t β (.heavy (some z) (.tapeMirror side)) x (wire sz (.cell i hi)) =
      x (wire sz (.cell i hi)) := by
  rw [one]
  cases hi <;> rfl

theorem old_tape (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (side : Bool) (x : State b) :
    List.ofFn (tape sz (fire sz t β (.heavy (some z) (.tapeMirror side)) x)) =
      if ports sz x z then Suffix.reflect side (List.ofFn (tape sz x))
      else List.ofFn (tape sz x) := by
  rw [Suffix.reflect_ofFn]
  have hs (i : Fin (k+r)) :
      tape sz (fire sz t β (.heavy (some z) (.tapeMirror side)) x) i =
        if ports sz x z then tape sz x (Suffix.index side i) else tape sz x i := by
    rw [tape,one]
    cases side <;> rfl
  split
  next h =>
    apply congrArg List.ofFn
    funext i
    rw [hs,ite_eq_left h]; rfl
  next h =>
    apply congrArg List.ofFn
    funext i
    rw [hs,ite_eq_right h]

theorem old_hw (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (side : Bool) (x : State b) :
    hw sz z (fire sz t β (.heavy (some z) (.tapeMirror side)) x) =
      (ports sz x z,ports sz x (spare z),
        if ports sz x z then Suffix.reflect side (List.ofFn (tape sz x))
        else List.ofFn (tape sz x)) := by
  rw [hw,old_port,old_port,old_tape]

private theorem splitTape {m : Nat} (h : 0 < m) (x : State m) :
    ∃ l : List Bool, List.ofFn x = x ⟨0,h⟩ :: l ∧
      ∀ y : State m, (∀ i, 0 < i.val → y i = x i) → List.ofFn y = y ⟨0,h⟩ :: l := by
  cases m with
  | zero => contradiction
  | succ m =>
    refine ⟨List.ofFn (fun i : Fin m => x i.succ),List.ofFn_succ,?_⟩
    intro y e
    rw [List.ofFn_succ]
    have h' : (fun i : Fin m => y i.succ) = (fun i : Fin m => x i.succ) := by
      funext i
      exact e _ (Nat.zero_lt_succ _)
    rw [h']
    rfl

private theorem hw_toHead (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (x : State b) (h : 0 < k+r) :
    hw sz z (fire sz t β (emit z .toHead) x) = Suffix.runZ [.toHead] (hw sz z x) := by
  obtain ⟨l,hl,ht⟩ := splitTape h (tape sz x)
  have he (i : Fin (k+r)) (hi : 0 < i.val) :
      tape sz (fire sz t β (emit z .toHead) x) i = tape sz x i := by
    have ne : (⟨0,h⟩ : Fin (k+r)) ≠ i := by intro e; subst i; exact Nat.lt_irrefl _ hi
    simp [tape,one,emit,physicalRow,gate,terminal,h,ne,idle,Row.run,source]
  unfold hw
  rw [ht _ he,hl]
  cases hz : x (wire sz (.y z)) <;>
    simp [ports,tape,one,emit,physicalRow,gate,terminal,h,idle,Row.run,source,hz,
      Suffix.runZ,Suffix.act]

private theorem hw_toPort (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (x : State b) (h : 0 < k+r) :
    hw sz z (fire sz t β (emit z .toPort) x) = Suffix.runZ [.toPort] (hw sz z x) := by
  obtain ⟨l,hl,_⟩ := splitTape h (tape sz x)
  have he : tape sz (fire sz t β (emit z .toPort) x) = tape sz x := by
    funext i
    simp [tape,one,emit,physicalRow,gate,terminal,idle,Row.run,source]
  unfold hw
  rw [he,hl]
  cases hz : x (wire sz (.y z)) <;>
    simp [ports,tape,one,emit,physicalRow,gate,terminal,h,idle,Row.run,source,
      hz,Ne.symm (ne_spare z),Suffix.runZ,Suffix.act]

private theorem empty_local (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (x : State b) (h : ¬0 < k+r) (g : Suffix.Gate)
    (hg : g = .toHead ∨ g = .toPort) :
    hw sz z (fire sz t β (emit z g) x) = Suffix.runZ [g] (hw sz z x) := by
  have empty (y : State b) : List.ofFn (tape sz y) = [] := by
    apply List.length_eq_zero_iff.mp
    rw [List.length_ofFn]
    omega
  rcases hg with rfl | rfl <;> unfold hw <;> rw [empty,empty] <;>
    cases hz : x (wire sz (.y z)) <;>
    simp [ports,one,emit,physicalRow,gate,terminal,h,idle,Row.run,source,hz,Suffix.runZ,Suffix.act]

theorem one_hw (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (g : Suffix.Gate) (x : State b) :
    hw sz z (fire sz t β (emit z g) x) = Suffix.runZ [g] (hw sz z x) := by
  cases g with
  | jZero | jOne =>
    rw [emit,old_hw]
    cases hz : ports sz x z <;> simp [hw,hz,Suffix.runZ,Suffix.act,Suffix.reflect]
  | toHead =>
    by_cases h : 0 < k+r
    · exact hw_toHead _ _ _ _ _ h
    · exact empty_local _ _ _ _ _ h _ (.inl rfl)
  | toPort =>
    by_cases h : 0 < k+r
    · exact hw_toPort _ _ _ _ _ h
    · exact empty_local _ _ _ _ _ h _ (.inr rfl)

theorem run_hw (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (w : Suffix.Word) (x : State b) :
    hw sz z (Assembler.run (fire sz t) β (w.map (emit z)) x) =
      Suffix.runZ w (hw sz z x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons,Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,
      ih,one_hw]
    rfl

theorem run_outside (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (w : Suffix.Word) (x : State b) (j : Site p k r) (hj : outside z j) :
    Assembler.run (fire sz t) β (w.map (emit z)) x (wire sz j) = x (wire sz j) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons,Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,
      ih,one_outside _ _ _ _ _ _ _ hj]

/-! Crossing a physical layer boundary. The end of the new logical
    tape is the concatenation of the old clocks and the permanent V bits. -/

theorem ports_pack (sz : b = dim p k r) (i : Fin (2^s)) (y : State b) (j : Port) :
    ports (extend sz s) (pack (i,y)) j = ports sz y j := by
  have ew : wire (extend sz s) (.y j) = (wire sz (.y j)).natAdd s :=
    old_wire sz s (.y j)
  rw [ports,ew,pack,Fin.addCases_right]; rfl

theorem tape_pack (sz : b = dim p k r) (i : Fin (2^s)) (y : State b) :
    List.ofFn (tape (extend sz s) (pack (i,y))) =
      List.ofFn (binary i) ++ List.ofFn (tape sz y) := by
  rw [← put_view sz y,pack_eq sz,PrefixMachine.tape_put sz]
  exact congrArg Prefix.HW.tape (PrefixMachine.hw_prepend sz (binary i) (view sz y))

theorem hw_pack (sz : b = dim p k r) (z : Port) (i : Fin (2^s)) (y : State b) :
    hw (extend sz s) z (pack (i,y)) =
      (ports sz y z,ports sz y (spare z),List.ofFn (binary i) ++ List.ofFn (tape sz y)) := by
  rw [hw,ports_pack sz,ports_pack sz,tape_pack sz]

theorem controlled_eq (s : Nat) (sz : b = dim p k r) (t : Taps p k)
    (t' : Taps p (s+k)) (β : Dye) (z : Port) (side : Bool)
    (i : Fin (2^s)) (y : State b) :
    Assembler.run (fire (extend sz s) t') β (word s (k+r) z side) (pack (i,y)) =
      pack (i,fire sz t β (.heavy (some z) (.tapeMirror side)) y) := by
  apply hw_ext (extend sz s) z
  · have he := Suffix.compileZ_eq side (ports sz y z) (ports sz y (spare z))
      (List.ofFn (binary i)) (List.ofFn (tape sz y))
    rw [List.length_ofFn,List.length_ofFn] at he
    rw [word,run_hw,hw_pack sz,hw_pack sz,old_port,old_port,old_tape]
    exact he
  · intro j hj
    rw [word,run_outside _ _ _ _ _ _ _ hj]
    cases j with
    | tape _ => contradiction
    | y q =>
      change ports (extend sz s) (pack (i,y)) q = ports (extend sz s) (pack (i,_)) q
      rw [ports_pack sz,ports_pack sz,old_port]
    | cell a hi =>
      have ew : wire (extend sz s) (.cell a hi) = (wire sz (.cell a hi)).natAdd s :=
        old_wire sz s (.cell a hi)
      rw [ew,pack,pack,Fin.addCases_right,Fin.addCases_right]
      exact (old_cell sz t β z side y a hi).symm

theorem old_involution (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (side : Bool) (y : State b) :
    fire sz t β (.heavy (some z) (.tapeMirror side))
      (fire sz t β (.heavy (some z) (.tapeMirror side)) y) = y := by
  apply hw_ext sz z
  · rw [old_hw,old_port,old_port,old_tape,hw]
    cases h : ports sz y z <;> simp [Suffix.reflect_twice]
  · intro j hj
    cases j with
    | tape _ => contradiction
    | cell _ _ => rw [old_cell,old_cell]
    | y q =>
      change ports sz (fire sz t β _ _) q = ports sz y q
      rw [old_port,old_port]

theorem old_conditional (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (side : Bool) (y : State b) :
    fire sz t β (.heavy (some z) (.tapeMirror side)) y =
      if y (wire sz (.y z)) then fire sz t β (.heavy none (.tapeMirror side)) y else y := by
  apply ext_wire sz
  intro j
  cases h : y (wire sz (.y z)) <;> simp only [Bool.false_eq_true,↓reduceIte,one] <;>
    cases j with
    | cell _ hi => cases hi <;> rfl
    | y _ => rfl
    | tape i =>
      cases side <;> simp [physicalRow,heavyRow,Row.run,move,guarded,source,terminal,h]

theorem pulse (s : Nat) (sz : b = dim p k r) (t : Taps p k)
    (t' : Taps p (s+k)) (β : Dye) (z : Port) (side : Bool)
    (i : Fin (2^s)) (y : State b) :
    Assembler.run (fire (extend sz s) t') β (word s (k+r) z side) (pack (i,y)) =
      pack (i,if y (wire sz (.y z)) then fire sz t β (.heavy none (.tapeMirror side)) y
              else y) := by
  rw [controlled_eq s sz t,old_conditional]

theorem certified (s k r : Nat) (z : Port) (side : Bool) :
    ∃ w : List Op, w.length ≤ s*s+43*s+7 ∧ (∀ g ∈ w, g ≠ Op.ring ∧ legal g) ∧
      ∀ {p b : Nat} (sz : b = dim p k r) (t : Taps p k) (t' : Taps p (s+k))
        (β : Dye) (i : Fin (2^s)) (y : State b),
        Assembler.run (fire (extend sz s) t') β w (pack (i,y)) =
          pack (i,fire sz t β (.heavy (some z) (.tapeMirror side)) y) :=
  ⟨word s (k+r) z side,word_size _ _ _ _,word_ordinary _ _ _ _,
    fun sz t t' β i y => controlled_eq s sz t t' β z side i y⟩

#print axioms ordinary
#print axioms word_ordinary
#print axioms word_size
#print axioms word_budget
#print axioms old_port
#print axioms old_cell
#print axioms old_tape
#print axioms one_hw
#print axioms run_hw
#print axioms run_outside
#print axioms hw_pack
#print axioms controlled_eq
#print axioms old_involution
#print axioms old_conditional
#print axioms pulse
#print axioms certified

end ReturnFocus.SuffixMachine
