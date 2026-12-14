import RomIndex
import Alphabet
import Assembler

/-!
Read one arbitrary Bridge.HasWord tag with the actual Locality machine.
There are no clean ancillas. The port toggled by the address query itself
also serves as the dirty address-work bit inside each of the two visits.
-/

namespace ReturnFocus.RomHW
open ClockCycle
open ReturnFocus.Locality
open ReturnFocus.PhysicalRing
open ReturnFocus.Bridge
open ReturnFocus.OpCodes (legal dictionary)
open ClockROM (Ix Work Body)

variable {p k r b s q c : Nat}

inductive G where
  | tape (side : Bool)
  | digits (side : Bool)
  | swap
  | flip
  | head
  | low
  | rom

abbrev W := List G

def emit (z : Port) : G → Op
  | .tape side => .heavy none (.tapeMirror side)
  | .digits side => .heavy none (.digitMirror side)
  | .swap => .heavy (some z) .digitSwap
  | .flip => .flip (.y z)
  | .head => .cnot .head (.y z)
  | .low => .cnot .lo (.y z)
  | .rom => .heavy none .rom

theorem ordinary (z : Port) (u : G) : emit z u ≠ .ring ∧ legal (emit z u) := by
  cases u <;> simp [emit,legal]

/-- A projection of arbitrary physical data onto the tape, one dirty
    port, and the pairs of cell bits in ternary coordinates. -/
abbrev Desk (q p : Nat) := State q × Work p Unit

def project (sz : b = dim (p+1) k r) (z : Port) (y : State b) : Desk (k+r) p :=
  (fun j => y (wire sz (.tape j)),
    y (wire sz (.y z)),
    (fun u => (y (wire sz (.cell (RomIndex.cell u) false)),
               y (wire sz (.cell (RomIndex.cell u) true)))),())

theorem proj_ext (sz : b = dim (p+1) k r) (z : Port) (x y : State b)
    (h : project sz z x = project sz z y)
    (others : ∀ j, j ≠ z → x (wire sz (.y j)) = y (wire sz (.y j))) : x = y := by
  apply ext_wire sz
  intro i
  cases i with
  | y j =>
    by_cases he : j = z
    · subst j
      exact congrArg (fun d => d.2.1) h
    · exact others _ he
  | tape j => exact congrArg (fun d => d.1 j) h
  | cell j hi =>
    have he := congrArg (fun d => d.2.2.1 (RomIndex.pos j)) h
    simp only [project,RomIndex.cell_pos,Prod.mk.injEq] at he
    cases hi
    · exact he.1
    · exact he.2

def head (u : State q) : Bool := if h : 0 < q then u ⟨0,h⟩ else false

def step (β : Dye) : G → Desk q p → Desk q p
  | .tape d,v => (fun i => v.1 (mirror i d),v.2)
  | .digits d,v => (v.1,v.2.1,ClockROM.permBody (RomIndex.reverse d) v.2.2)
  | .swap,v => (v.1,ClockROM.pulse (ClockROM.permBody ClockROM.atZero) v.2)
  | .flip,v => (v.1,!(v.2.1),v.2.2)
  | .head,v => (v.1,ClockROM.inject (head v.1) v.2)
  | .low,v => (v.1,ClockROM.inject (v.2.2.1 ClockROM.origin).1 v.2)
  | .rom,v => (v.1,ClockROM.rom (RomIndex.colour p β) v.2)

def run (β : Dye) : W → Desk q p → Desk q p
  | [],v => v
  | g::gs,v => run β gs (step β g v)

theorem app (β : Dye) (xs ys : W) (v : Desk q p) :
    run β (xs++ys) v = run β ys (run β xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,run,ih,run]

theorem one (sz : b = dim p k r) (t : Taps p k) (β : Dye) (op : Op)
    (y : State b) (j : Site p k r) :
    fire sz t β op y (wire sz j) =
      (physicalRow t β j op).run (fun a => y (wire sz (source t j a))) := by
  simp only [fire,machine,Syntax.act,wire,Fin.cast_cast,Fin.cast_refl,id_eq,decode_encode]
  rfl

theorem other_one (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : G) (z j : Port) (hj : j ≠ z) (y : State b) :
    fire sz t β (emit z g) y (wire sz (.y j)) = y (wire sz (.y j)) := by
  rw [one]
  cases g <;> simp [emit,physicalRow,heavyRow,idle,gate,terminal,Row.run,source,Ne.symm hj]

theorem project_tape (sz : b = dim (p+1) k r) (t : Taps (p+1) k) (β : Dye)
    (g : G) (z : Port) (y : State b) (j : Fin (k+r)) :
    fire sz t β (emit z g) y (wire sz (.tape j)) = (step β g (project sz z y)).1 j := by
  rw [one]
  cases g with
  | tape side => cases side <;> rfl
  | _ => simp [emit,physicalRow,heavyRow,idle,gate,terminal,Row.run,source,step,project]

theorem project_port (sz : b = dim (p+1) k r) (t : Taps (p+1) k) (β : Dye)
    (g : G) (z : Port) (y : State b) :
    fire sz t β (emit z g) y (wire sz (.y z)) = (step β g (project sz z y)).2.1 := by
  rw [one]
  cases g with
  | head =>
    by_cases h : 0 < k+r <;>
      simp [emit,physicalRow,gate,idle,terminal,Row.run,source,step,ClockROM.inject,head,project,h]
  | low =>
    simp [emit,physicalRow,gate,terminal,Row.run,source,step,ClockROM.inject,
      project,RomIndex.cell_origin]
  | flip => simp [emit,physicalRow,gate,terminal,Row.run,source,step,project]
  | _ => rfl

theorem project_cell (sz : b = dim (p+1) k r) (t : Taps (p+1) k) (β : Dye)
    (g : G) (z : Port) (y : State b) (j : ClockROM.Site p) :
    (fire sz t β (emit z g) y (wire sz (.cell (RomIndex.cell j) false)),
     fire sz t β (emit z g) y (wire sz (.cell (RomIndex.cell j) true))) =
      (step β g (project sz z y)).2.2.1 j := by
  rw [one,one]
  cases g with
  | digits side =>
    cases side <;>
      simp [emit,physicalRow,heavyRow,move,guarded,Row.run,source,route,step,
        project,ClockROM.permBody,RomIndex.digit_mirror]
    constructor <;> rfl
  | swap =>
    simp [emit,physicalRow,heavyRow,move,guarded,Row.run,source,route,step,
      terminal,project,ClockROM.pulse,ClockROM.permBody,RomIndex.digit_swap]
    by_cases h : y (wire sz (.y z)) = true <;> simp [h] <;> first | rfl | constructor <;> rfl
  | tape => rfl
  | rom => rfl
  | _ => simp [emit,physicalRow,idle,gate,terminal,Row.run,source,step,project,ClockROM.inject]

theorem project_one (sz : b = dim (p+1) k r) (t : Taps (p+1) k) (β : Dye)
    (g : G) (z : Port) (y : State b) :
    project sz z (fire sz t β (emit z g) y) = step β g (project sz z y) := by
  refine Prod.ext (funext (project_tape sz t β g z y)) (Prod.ext (project_port sz t β g z y)
    (Prod.ext (funext (project_cell sz t β g z y)) ?_))
  exact Subsingleton.elim _ _

theorem project_run (sz : b = dim (p+1) k r) (t : Taps (p+1) k) (β : Dye)
    (gs : W) (z : Port) (y : State b) :
    project sz z (Assembler.run (fire sz t) β (gs.map (emit z)) y) =
      run β gs (project sz z y) := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih =>
    change project sz z (Assembler.run (fire sz t) β (gs.map (emit z))
      (fire sz t β (emit z g) y)) = _
    rw [ih,project_one,run]

theorem other_run (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (gs : W) (z j : Port) (hj : j ≠ z) (y : State b) :
    Assembler.run (fire sz t) β (gs.map (emit z)) y (wire sz (.y j)) = y (wire sz (.y j)) := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih =>
    change Assembler.run (fire sz t) β (gs.map (emit z))
      (fire sz t β (emit z g) y) (wire sz (.y j)) = _
    rw [ih,other_one sz t β g z j hj]

/-! Conjugation by the two reflections. Tape and digit shifts have
    opposite word orders: the digit action is already a pullback. -/

def tapeLeft : Nat → W
  | 0 => []
  | n+1 => tapeLeft n ++ [.tape true,.tape false]

def tapeRight : Nat → W
  | 0 => []
  | n+1 => .tape false :: .tape true :: tapeRight n

def digitLeft : Nat → W
  | 0 => []
  | n+1 => digitLeft n ++ [.digits false,.digits true]

def digitRight : Nat → W
  | 0 => []
  | n+1 => .digits true :: .digits false :: digitRight n

theorem tape_left (β : Dye) (n : Nat) (d : Desk (q+1) p) :
    run β (tapeLeft n) d = (fun i => d.1 (ClockROM.forward n i),d.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (i : Ix q) :
        ClockROM.forward n (ClockROM.nextIx i) = ClockROM.nextIx (ClockROM.forward n i) := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ih => rw [ClockROM.forward,ih,ClockROM.forward]
    rw [tapeLeft,app,ih]
    simp only [run,step,RomIndex.mirror_next,eq,ClockROM.forward]

theorem tape_right (β : Dye) (n : Nat) (d : Desk (q+1) p) :
    run β (tapeRight n) d = (fun i => d.1 (ClockROM.backward n i),d.2) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have eq (i : Ix q) :
        ClockROM.prevIx (ClockROM.backward n i) = ClockROM.backward n (ClockROM.prevIx i) := by
      clear ih
      induction n generalizing i with
      | zero => rfl
      | succ n ih => rw [ClockROM.backward,ih,ClockROM.backward]
    rw [tapeRight,run,run,ih]
    simp only [step,RomIndex.mirror_prev,eq,ClockROM.backward]

def fetch (i : Nat) := tapeLeft i ++ [.head] ++ tapeRight i

theorem fetch_ok (β : Dye) (i : Nat) (hi : i < q) (d : Desk q p) :
    run β (fetch i) d = (d.1,ClockROM.inject (d.1 ⟨i,hi⟩) d.2) := by
  cases q with
  | zero => omega
  | succ q =>
    rw [fetch,app,app,tape_left,run,run,tape_right]
    have h : head (fun j : Ix q => d.1 (ClockROM.forward i j)) = d.1 ⟨i,hi⟩ := by
      change d.1 (ClockROM.forward i 0) = _
      rw [ClockROM.forward_origin _ hi]
    simp only [step,ClockROM.forward_backward,h]

def fwd (n : Nat) (u : ClockROM.Site p) : ClockROM.Site p :=
  fun j => u (ClockROM.forward n j)

def bwd (n : Nat) (u : ClockROM.Site p) : ClockROM.Site p :=
  fun j => u (ClockROM.backward n j)

theorem digit_left (β : Dye) (n : Nat) (d : Desk q p) :
    run β (digitLeft n) d = (d.1,d.2.1,ClockROM.permBody (fwd n) d.2.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he (i : ClockROM.Site p) :
        fwd n (RomIndex.reverse false (RomIndex.reverse true i)) = fwd (n+1) i := by
      funext j
      simp only [fwd,RomIndex.reverse,RomIndex.mirror_next,ClockROM.forward]
    rw [digitLeft,app,ih]
    simp only [run,step,ClockROM.permBody,he]

theorem digit_right (β : Dye) (n : Nat) (d : Desk q p) :
    run β (digitRight n) d = (d.1,d.2.1,ClockROM.permBody (bwd n) d.2.2) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have he (i : ClockROM.Site p) :
        RomIndex.reverse true (RomIndex.reverse false (bwd n i)) = bwd (n+1) i := by
      funext j
      simp only [bwd,RomIndex.reverse,RomIndex.mirror_prev,ClockROM.backward]
    rw [digitRight,run,run,ih]
    simp only [step,ClockROM.permBody,he]

def digitAt (j : Nat) := digitRight j ++ [.swap] ++ digitLeft j

theorem digit_at (β : Dye) (j : Ix p) (d : Desk q p) :
    run β (digitAt j.val) d =
      (d.1,ClockROM.pulse (ClockROM.permBody (ClockROM.atDigit j)) d.2) := by
  rw [digitAt,app,app,digit_right,run,run,digit_left]
  have hb (i : ClockROM.Site p) : bwd j.val (fwd j.val i) = i := by
    funext k
    simp [bwd,fwd]
  by_cases he : d.2.1 = true
  · simp only [step,ClockROM.pulse,he,↓reduceIte,ClockROM.permBody]
    rfl
  · simp [step,ClockROM.pulse,he,ClockROM.permBody,hb]

/-! The physical dirty-port address algorithm. -/
def front (hs : s ≤ q) (u : State q) : State s := fun j => u (j.castLE hs)

def injectConst (b : Bool) : W := if b then [.flip] else []

def fetchBit (s : Nat) (tag : ClockROM.Tag c) (j : Nat) : W :=
  if hj : j < s then fetch j else
    if h : j < s+c then injectConst (tag ⟨j-s,by omega⟩)
    else injectConst (decide (j = s+c))

theorem injectConst_eq (β : Dye) (b : Bool) (d : Desk q p) :
    run β (injectConst b) d = (d.1,ClockROM.inject b d.2) := by
  cases b <;> simp [injectConst,run,step,ClockROM.inject]

theorem fetchBit_eq (hs : s ≤ q) (β : Dye) (tag : ClockROM.Tag c)
    (j : Ix p) (d : Desk q p) :
    run β (fetchBit s tag j.val) d =
      (d.1,ClockROM.inject (ClockROM.wordBit (front hs d.1) tag j) d.2) := by
  by_cases hj : j.val < s
  · rw [fetchBit,dite_eq_left hj,fetch_ok β _ (by omega),ClockROM.wordBit,dite_eq_left hj]
    rfl
  · rw [fetchBit,dite_eq_right hj,ClockROM.wordBit,dite_eq_right hj]
    split <;> rw [injectConst_eq]

def bitStep (s : Nat) (tag : ClockROM.Tag c) (j : Nat) : W :=
  let once := fetchBit s tag j ++ digitAt j
  once ++ once

theorem bitStep_eq (hs : s ≤ q) (β : Dye) (tag : ClockROM.Tag c)
    (j : Ix p) (d : Desk q p) :
    run β (bitStep s tag j.val) d =
      (d.1,ClockROM.borrowed (ClockROM.wordBit (front hs d.1) tag j)
        (ClockROM.permBody (ClockROM.atDigit j)) d.2) := by
  simp only [bitStep,app,digit_at,fetchBit_eq hs,ClockROM.borrowed]

def walk (s : Nat) (tag : ClockROM.Tag c) : Nat → W
  | 0 => []
  | n+1 => walk s tag n ++ bitStep s tag n

theorem walk_eq (hs : s ≤ q) (β : Dye) (tag : ClockROM.Tag c)
    (n : Nat) (hn : n ≤ p+1) (d : Desk q p) :
    run β (walk s tag n) d =
      (d.1,ClockROM.walk (ClockROM.wordBit (front hs d.1) tag) n d.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,app,ih (by omega)]
    have h : n < p+1 := hn
    rw [bitStep_eq hs β tag ⟨n,h⟩,ClockROM.walk,dite_eq_left h]

def visit (s : Nat) (tag : ClockROM.Tag c) : W :=
  let path := walk s tag (s+c+1)
  path ++ [.rom] ++ path

theorem visit_eq (hs : s ≤ q) (hp : s+c ≤ p) (β : Dye) (tag : ClockROM.Tag c)
    (d : Desk q p) :
    run β (visit s tag) d =
      (d.1, ClockROM.visit (RomIndex.colour p β)
        (ClockROM.wordBit (front hs d.1) tag) (s+c+1) d.2) := by
  have fit : s+c+1 ≤ p+1 := by omega
  simp only [visit,app,run,step,walk_eq hs β tag _ fit,ClockROM.visit]

def inspect (s : Nat) (tag : ClockROM.Tag c) : W :=
  let once := visit s tag ++ [.low]
  once ++ once

theorem inspect_eq (hs : s ≤ q) (hp : s+c ≤ p) (β : Dye) (tag : ClockROM.Tag c)
    (d : Desk q p) :
    run β (inspect s tag) d =
      (d.1,ClockROM.inject
        (RomIndex.colour p β (ClockROM.address p (front hs d.1) tag)) d.2) := by
  have fit : s+c+1 ≤ p+1 := by omega
  simp only [inspect,app,run,step,visit_eq hs hp,ClockROM.visit_eq _ _ _ fit,
    ClockROM.address,ClockROM.rom,ClockROM.raw,ClockROM.colourCell,ClockROM.inject]
  simp
  cases (d.2.2.1 ClockROM.origin).1 <;> simp

/-! Lifting the whole word back to physical bit numbers. -/

def changePort (z : Port) (v : Frame p k r) : Frame p k r :=
  {v with port := fun j => if z = j then !(v.port j) else v.port j}

theorem flip_eq (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (v : Frame p k r) :
    fire sz t β (.flip (.y z)) (put sz v) = put sz (changePort z v) := by
  apply ext_wire sz
  intro i
  rw [fire_wire,put_wire]
  cases i with
  | y j =>
    by_cases h : z = j <;> simp [physicalRow,gate,terminal,idle,Row.run,source,
      PhysicalRing.read,changePort,h]
  | _ => simp [physicalRow,gate,terminal,idle,Row.run,source,PhysicalRing.read,changePort]

theorem flip_pack (sz : b = dim p k r) (t : Taps p (s+k)) (β : Dye)
    (z : Port) (i : Fin (2^s)) (y : State b) :
    fire (extend sz s) t β (.flip (.y z)) (pack (i,y)) =
      pack (i,fire sz (fun _ => none) β (.flip (.y z)) y) := by
  rw [← put_view sz y,pack_eq,flip_eq,flip_eq,pack_eq]
  rfl

theorem prefix_pack (sz : b = dim (p+1) k r) (z : Port) (i : Fin (2^s)) (y : State b) :
    front (show s ≤ s+k+r by omega) (project (extend sz s) z (pack (i,y))).1 = binary i := by
  funext j
  change pack (i,y) (wire (extend sz s) (.tape ((j.castAdd k).castAdd r))) = _
  rw [clock_wire sz j]
  simp [pack]

theorem machine_inspect (sz : b = dim (p+1) k r) (t : Taps (p+1) k)
    (hs : s ≤ k+r) (hp : s+c ≤ p) (β : Dye) (tag : ClockROM.Tag c)
    (z : Port) (y : State b) :
    Assembler.run (fire sz t) β ((inspect s tag).map (emit z)) y =
      if RomIndex.colour p β
          (ClockROM.address p (front hs (project sz z y).1) tag)
      then fire sz t β (.flip (.y z)) y else y := by
  apply proj_ext sz z
  · rw [project_run,inspect_eq hs hp]
    generalize he : RomIndex.colour p β (ClockROM.address p (front hs (project sz z y).1) tag) = flag
    cases flag with
    | false => simp [ClockROM.inject]
    | true =>
      simp only [↓reduceIte]
      rw [show Op.flip (.y z) = emit z .flip by rfl,project_one]
      simp [step,ClockROM.inject]
  · intro j hj
    rw [other_run _ _ _ _ _ _ hj]
    split
    · exact (other_one sz t β .flip z j hj y).symm
    · rfl

theorem physical_tag (g : Op) : RomIndex.tag dictionary g = binary (OpCodes.tag g) := by
  funext j
  have he := RomIndex.tag_list dictionary g
  rw [OpCodes.dictionary_tag,Bridge.data] at he
  have hj := congrArg (fun l : List Bool => l[j.val]?) he
  simpa only [List.getElem?_ofFn,j.isLt,↓reduceDIte,Option.some.injEq] using hj

def word (s : Nat) (g : Op) (z : Port) : List Op :=
  (inspect s (binary (OpCodes.tag g))).map (emit z)

open scoped Classical

theorem selected_query (g : Op) (z : Port) (sz : b = dim p k r) (t : Taps p (s+k))
    (P : Word Op s b) (hp : s+23+1 ≤ p) (β : Dye) (hw : HasWord dictionary P β)
    (i : Fin (2^s)) (y : State b) :
    Assembler.run (fire (extend sz s) t) β (word s g z) (pack (i,y)) =
      pack (i,if P.name i = g then fire sz (fun _ => none) β (.flip (.y z)) y else y) := by
  cases p with
  | zero => omega
  | succ p =>
    have h := machine_inspect (extend sz s) t (show s ≤ s+k+r by omega)
      (show s+23 ≤ p by omega) β (RomIndex.tag dictionary g) z (pack (i,y))
    rw [prefix_pack sz z i y,flip_pack sz t β z i y] at h
    rw [word,← physical_tag,h]
    have hcol := RomIndex.has_colour hw (show s+23 ≤ p by omega) (binary i) g
    rw [num_binary] at hcol
    simp only [hcol]
    split <;> rfl

theorem word_ordinary (s : Nat) (g : Op) (z : Port) :
    ∀ u ∈ word s g z, u ≠ Op.ring ∧ legal u := by
  intro u hu
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  exact ordinary z v

/-! Uniform length, including both complete visits and all mirror letters. -/
theorem lengths (n : Nat) : (tapeLeft n).length = 2*n ∧
    (tapeRight n).length = 2*n ∧ (digitLeft n).length = 2*n ∧ (digitRight n).length = 2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [tapeLeft,tapeRight,digitLeft,digitRight,List.length_append,List.length_cons,
      List.length_nil,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    omega

theorem fetch_size (s : Nat) (tag : ClockROM.Tag c) (j : Nat) :
    (fetchBit s tag j).length ≤ 4*j+1 := by
  have hc (flag : Bool) : (injectConst flag).length ≤ 1 := by
    cases flag <;> decide
  unfold fetchBit
  split
  · simp only [fetch,List.length_append,List.length_cons,List.length_nil,
      (lengths j).1,(lengths j).2.1]
    omega
  · split <;> exact Nat.le_trans (hc _) (by omega)

theorem walk_size (s : Nat) (tag : ClockROM.Tag c) (n : Nat) :
    (walk s tag n).length ≤ 16*n^2 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := fetch_size s tag n
    simp only [walk,bitStep,digitAt,List.length_append,List.length_cons,List.length_nil,
      (lengths n).2.2.1,(lengths n).2.2.2,Nat.pow_two,Nat.succ_mul,Nat.mul_succ] at *
    omega

theorem word_size (hs : 0 < s) (g : Op) (z : Port) : (word s g z).length ≤ 2^20*s^2 := by
  have h := walk_size s (binary (OpCodes.tag g)) (s+23+1)
  have h₁ := Nat.pow_le_pow_left (show s+23+1 ≤ 25*s by omega) 2
  rw [Nat.mul_pow] at h₁
  have h₂ : 0 < s^2 := Nat.pow_pos hs
  simp only [word,List.length_map,inspect,visit,List.length_append,List.length_cons,List.length_nil]
  omega

theorem query (s : Nat) (hs : 0 < s) (g : Op) (z : Port) :
    ∃ w : List Op, w.length ≤ 2^20*s^2 ∧ (∀ u ∈ w, u ≠ Op.ring ∧ legal u) ∧
      ∀ p r k b (sz : b = dim p k r) (t : Taps p (s+k)) (P : Word Op s b),
        s+23+1 ≤ p → ∀ β, HasWord dictionary P β → ∀ i y,
        Assembler.run (fire (extend sz s) t) β w (pack (i,y)) =
          pack (i,if P.name i = g then fire sz (fun _ => none) β (.flip (.y z)) y else y) := by
  exact ⟨word s g z,word_size hs g z,word_ordinary s g z,
    fun _ _ _ _ sz t P hp β hw i y => selected_query g z sz t P hp β hw i y⟩

#check query
#print axioms ordinary
#print axioms proj_ext
#print axioms project_one
#print axioms project_run
#print axioms other_run
#print axioms fetch_ok
#print axioms digit_at
#print axioms fetchBit_eq
#print axioms bitStep_eq
#print axioms walk_eq
#print axioms visit_eq
#print axioms inspect_eq
#print axioms flip_pack
#print axioms prefix_pack
#print axioms machine_inspect
#print axioms physical_tag
#print axioms selected_query
#print axioms word_size
#print axioms word_ordinary
#print axioms query

end ReturnFocus.RomHW
