import Prefix
import PhysicalRing
import Assembler
import Alphabet

/-!
The physical increment block on Locality.machine, with the very same
packed indices and arbitrary ROM colours/tap table used by the other blocks.
The prefix consists of the newly internalized clock. Existing clocks,
all cells, ports and the permanent V suffix are restored.
-/

namespace ReturnFocus.PrefixMachine
open ClockCycle
open Locality
open PhysicalRing
open Bridge (Dye)
open OpCodes (legal)

variable {p k r b s : Nat}

def port : Prefix.Pin → Port
  | .t => 0
  | .a => 1
  | .b => 2

/-- The three routed gate pins use ports 0,1,2. Port 3 is the dirty spare. -/
def emit : Prefix.Op → Op
  | .jZero => .heavy none (.tapeMirror false)
  | .jOne => .heavy none (.tapeMirror true)
  | .toHead q => .cnot (.y (port q)) .head
  | .toPin q => .cnot .head (.y (port q))
  | .swapSpare q => .swap (.y (port q)) (.y 3)
  | .neg => .flip (.y 0)
  | .cx => .cnot (.y 1) (.y 0)
  | .ccx => .toffoli (.y 1) (.y 2) (.y 0)

theorem ordinary (a : Prefix.Op) : emit a ≠ Op.ring ∧ legal (emit a) := by
  cases a with
  | swapSpare q => cases q <;> simp [emit,port,legal] <;> decide
  | _ => simp [emit,legal] <;> decide

def inc (s : Nat) := (Prefix.increment s).map emit

theorem inc_size (s : Nat) : (inc s).length ≤ 2^7*s^4 := by
  rw [inc,List.length_map]
  exact Prefix.increment_size s

theorem inc_ordinary (s : Nat) : ∀ g ∈ inc s, g ≠ Op.ring ∧ legal g := by
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact ordinary a

def tape (sz : b = dim p k r) (x : State b) : State (k+r) :=
  fun j => x (wire sz (.tape j))

def ports (sz : b = dim p k r) (x : State b) : State 64 :=
  fun j => x (wire sz (.y j))

def hw (sz : b = dim p k r) (x : State b) : Prefix.HW :=
  ⟨(ports sz x 0,ports sz x 1,ports sz x 2),ports sz x 3,List.ofFn (tape sz x)⟩

/-- The complement of the four ports and the whole tape. -/
def outside : Site p k r → Prop
  | .cell _ _ => True
  | .y j => 4 ≤ j.val
  | .tape _ => False

theorem hw_ext (sz : b = dim p k r) {x y : State b} (h : hw sz x = hw sz y)
    (ho : ∀ i, outside i → x (wire sz i) = y (wire sz i)) : x = y := by
  apply ext_wire sz
  intro i
  cases i with
  | cell i hi => exact ho _ trivial
  | y j =>
    by_cases h4 : 4 ≤ j.val
    · exact ho (.y j) h4
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      simp only [Fin.ext_iff]
      omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact congrArg (fun v : Prefix.HW => v.pins.1) h
    · exact congrArg (fun v : Prefix.HW => v.pins.2.1) h
    · exact congrArg (fun v : Prefix.HW => v.pins.2.2) h
    · exact congrArg Prefix.HW.spare h
  | tape j =>
    have hh : List.ofFn (tape sz x) = List.ofFn (tape sz y) := congrArg Prefix.HW.tape h
    have he := congrArg (fun l : List Bool => l[j.val]?) hh
    simpa only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq, tape] using he

theorem one (sz : b = dim p k r) (t : Taps p k) (β : Dye) (a : Op)
    (x : State b) (i : Site p k r) :
    fire sz t β a x (wire sz i) =
      (physicalRow t β i a).run (fun u => x (wire sz (source t i u))) := by
  simp only [fire,machine,Syntax.act,wire,Fin.cast_cast,Fin.cast_refl,id_eq,decode_encode]
  rfl

theorem one_outside (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (a : Prefix.Op) (x : State b) (i : Site p k r) (hi : outside i) :
    fire sz t β (emit a) x (wire sz i) = x (wire sz i) := by
  rw [one]
  cases i with
  | tape j => contradiction
  | cell i hi =>
    cases a <;> simp [emit,physicalRow,heavyRow,gate,terminal,Row.run,idle,source]
  | y j =>
    change 4 ≤ j.val at hi
    have hj0 : (0:Port) ≠ j := by intro e; subst j; contradiction
    have hj1 : (1:Port) ≠ j := by intro e; subst j; contradiction
    have hj2 : (2:Port) ≠ j := by intro e; subst j; contradiction
    have hj3 : (3:Port) ≠ j := by intro e; subst j; contradiction
    have hp (q : Prefix.Pin) : port q ≠ j := by
      cases q
      · exact hj0
      · exact hj1
      · exact hj2
    cases a <;> simp [emit,physicalRow,heavyRow,gate,terminal,Row.run,idle,source,
      hj0,hj3,hp]

/-- Any nonempty tape is a head followed by a tail. The same tail also
    represents every function which agrees on all positive coordinates. -/
private theorem splitTape {m : Nat} (h : 0 < m) (x : State m) :
    ∃ l : List Bool, List.ofFn x = x ⟨0,h⟩ :: l ∧
      ∀ y : State m, (∀ i, 0 < i.val → y i = x i) → List.ofFn y = y ⟨0,h⟩ :: l := by
  cases m with
  | zero => contradiction
  | succ m =>
    refine ⟨List.ofFn (fun i : Fin m => x i.succ),List.ofFn_succ,?_⟩
    intro y e
    rw [List.ofFn_succ]
    have he : (fun i : Fin m => y i.succ) = (fun i : Fin m => x i.succ) := by
      funext i
      exact e _ (Nat.zero_lt_succ _)
    rw [he]
    rfl

private theorem tape_refl (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (side : Bool) (x : State b) :
    List.ofFn (tape sz (fire sz t β (.heavy none (.tapeMirror side)) x)) =
      Suffix.reflect side (List.ofFn (tape sz x)) := by
  rw [Suffix.reflect_ofFn]
  apply congrArg List.ofFn
  funext i
  unfold tape
  rw [one]
  cases side <;> rfl

private theorem head_change (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (q : Prefix.Pin) (x : State b) (h : 0 < k+r) :
    ∃ l : List Bool,
      List.ofFn (tape sz x) = tape sz x ⟨0,h⟩ :: l ∧
      List.ofFn (tape sz (fire sz t β (emit (.toHead q)) x)) =
        (tape sz x ⟨0,h⟩ ^^ ports sz x (port q)) :: l := by
  obtain ⟨l,hl,hu⟩ := splitTape h (tape sz x)
  refine ⟨l,hl,?_⟩
  have he (i : Fin (k+r)) (hi : 0 < i.val) :
      tape sz (fire sz t β (emit (.toHead q)) x) i = tape sz x i := by
    have ne : (⟨0,h⟩ : Fin (k+r)) ≠ i := by intro e; subst i; exact Nat.lt_irrefl _ hi
    simp [tape,one,emit,physicalRow,gate,terminal,h,ne,idle,Row.run,source]
  rw [hu _ he]
  simp [tape,ports,one,emit,physicalRow,gate,terminal,h,Row.run,source]

private theorem hw_refl (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (a : Prefix.Op) (x : State b) (ha : a = .jZero ∨ a = .jOne) :
    hw sz (fire sz t β (emit a) x) = Prefix.act a (hw sz x) := by
  rcases ha with rfl|rfl <;> simp only [hw,emit,tape_refl,Prefix.act] <;>
    simp [ports,one,physicalRow,heavyRow,idle,Row.run,source,Suffix.reflect]

private theorem hw_toHead (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (q : Prefix.Pin) (x : State b) (h : 0 < k+r) :
    hw sz (fire sz t β (emit (.toHead q)) x) = Prefix.act (.toHead q) (hw sz x) := by
  obtain ⟨l,hl,he⟩ := head_change sz t β q x h
  unfold hw
  rw [he,hl]
  cases q <;> simp [ports,one,emit,physicalRow,gate,terminal,h,idle,Row.run,source,
    Prefix.act,Prefix.view,Prefix.plug,Prefix.write,Prefix.read,Suffix.act,port]

private theorem hw_toPin (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (q : Prefix.Pin) (x : State b) (h : 0 < k+r) :
    hw sz (fire sz t β (emit (.toPin q)) x) = Prefix.act (.toPin q) (hw sz x) := by
  obtain ⟨l,hl,_⟩ := splitTape h (tape sz x)
  have he : tape sz (fire sz t β (emit (.toPin q)) x) = tape sz x := by
    funext i
    simp [tape,one,emit,physicalRow,gate,terminal,idle,Row.run,source]
  unfold hw
  rw [he,hl]
  cases q <;> simp [ports,tape,one,emit,physicalRow,gate,terminal,h,idle,Row.run,source,
    Prefix.act,Prefix.view,Prefix.plug,Prefix.write,Prefix.read,Suffix.act,port] <;> try decide

/-- Exact action of all 14 physical letters on the full Prefix.HW state.
    Nonempty tape is needed only for accessing the terminal. -/
theorem one_hw (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (a : Prefix.Op) (x : State b) (h : 0 < k+r) :
    hw sz (fire sz t β (emit a) x) = Prefix.act a (hw sz x) := by
  cases a with
  | jZero => exact hw_refl sz t β _ x (.inl rfl)
  | jOne => exact hw_refl sz t β _ x (.inr rfl)
  | toHead q => exact hw_toHead sz t β q x h
  | toPin q => exact hw_toPin sz t β q x h
  | swapSpare q =>
    have he : tape sz (fire sz t β (emit (.swapSpare q)) x) = tape sz x := by
      funext i
      simp [tape,one,emit,physicalRow,gate,terminal,idle,Row.run,source]
    unfold hw
    rw [he]
    cases q <;> simp [ports,one,emit,physicalRow,gate,terminal,idle,Row.run,source,
      Prefix.act,Prefix.write,Prefix.read,port]
  | neg | cx | ccx =>
    unfold hw
    simp [ports,one,emit,physicalRow,gate,terminal,idle,Row.run,source,Prefix.act]
    apply congrArg List.ofFn
    funext i
    simp [tape,one,physicalRow,gate,terminal,idle,Row.run,source]

theorem run_hw (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (w : Prefix.Word) (x : State b) (h : 0 < k+r) :
    hw sz (Assembler.run (fire sz t) β (w.map emit) x) = Prefix.run w (hw sz x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,ih,
      one_hw _ _ _ _ _ h,Prefix.run]

theorem run_outside (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (w : Prefix.Word) (x : State b) (i : Site p k r) (hi : outside i) :
    Assembler.run (fire sz t) β (w.map emit) x (wire sz i) = x (wire sz i) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,ih,
      one_outside _ _ _ _ _ _ hi]

theorem tape_put (sz : b = dim p k r) (z : Frame p k r) :
    List.ofFn (tape sz (put sz z)) = List.ofFn z.clk ++ List.ofFn z.extra := by
  have he : tape sz (put sz z) = Suffix.join z.clk z.extra := by
    funext i
    rw [tape,put_wire]
    rfl
  rw [he,Suffix.join_ofFn]

theorem hw_prepend (sz : b = dim p k r) (x : State s) (z : Frame p k r) :
    hw (extend sz s) (put (extend sz s) (prepend x z)) =
      ⟨(z.port 0,z.port 1,z.port 2), z.port 3,
        List.ofFn x ++ (List.ofFn z.clk ++ List.ofFn z.extra)⟩ := by
  rw [hw,tape_put]
  have h : (prepend x z).clk = Suffix.join x z.clk := rfl
  rw [h,Suffix.join_ofFn,List.append_assoc]
  simp only [ports,put_wire,PhysicalRing.read,prepend]

theorem prepend_outside (sz : b = dim p k r) (x x' : State s) (z : Frame p k r)
    (i : Site p (s+k) r) (hi : outside i) :
    put (extend sz s) (prepend x z) (wire (extend sz s) i) =
      put (extend sz s) (prepend x' z) (wire (extend sz s) i) := by
  rw [put_wire,put_wire]
  cases i with
  | tape _ => contradiction
  | _ => rfl

/-- The action is independent of the colours and of *all* tape taps.
    In particular a suffix may contain any collection of older clocks. -/
theorem inc_prepend (s : Nat) (sz : b = dim p k r) (t : Taps p (s+k)) (β : Dye)
    (x : State s) (z : Frame p k r) :
    Assembler.run (fire (extend sz s) t) β (inc s) (put (extend sz s) (prepend x z)) =
      put (extend sz s) (prepend (increment s x) z) := by
  by_cases hs : 0 < s
  · apply hw_ext (extend sz s)
    · rw [inc,run_hw _ _ _ _ _ (by omega),hw_prepend sz,hw_prepend sz,Prefix.increment_eq]
    · intro i hi
      rw [inc,run_outside _ _ _ _ _ _ hi]
      exact prepend_outside sz _ _ z i hi
  · have he : s = 0 := by omega
    subst s
    have hx : increment 0 x = x := by funext i; exact Fin.elim0 i
    rw [hx]
    rfl

theorem inc_eq (s : Nat) (sz : b = dim p k r) (t : Taps p (s+k)) (β : Dye)
    (i : Fin (2^s)) (y : State b) :
    Assembler.run (fire (extend sz s) t) β (inc s) (pack (i,y)) =
      pack (tick (Nat.two_pow_pos s) i,y) := by
  rw [← put_view sz y,pack_eq sz,pack_eq sz,inc_prepend s sz,increment,num_binary]

/-- Exactly the increment obligation of the assembly step (prior to
    absorbing the explicit bound into the common budget). -/
theorem certified (s : Nat) :
    ∃ w : List Op, w.length ≤ 2^7*s^4 ∧
      (∀ g ∈ w, g ≠ .ring ∧ legal g) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p (s+k)) (β : Dye)
        (i : Fin (2^s)) (y : State b),
        Assembler.run (fire (extend sz s) t) β w (pack (i,y)) =
          pack (tick (Nat.two_pow_pos s) i,y) :=
  ⟨inc s,inc_size s,inc_ordinary s,fun sz t β i y => inc_eq s sz t β i y⟩

#print axioms ordinary
#print axioms inc_size
#print axioms inc_ordinary
#print axioms hw_ext
#print axioms one
#print axioms one_outside
#print axioms one_hw
#print axioms run_hw
#print axioms run_outside
#print axioms tape_put
#print axioms hw_prepend
#print axioms inc_prepend
#print axioms inc_eq
#print axioms certified

end ReturnFocus.PrefixMachine
