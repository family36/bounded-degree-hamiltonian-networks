import AlignedRoute
import Field

/-!
Uniform finite-state recognition of the physical letter at an arbitrary
address of a padded gate slot. No part of this proof treats an unknown
gate table or its wire locations as constant advice.
-/
namespace ReturnFocus.AlignedScan
open ClockCycle
open Locality (Op Port Pin Site)
open AlignedRoute (Slot Gate d stride lookup partAt parts visitAt accessAt)
open ScanKit (Cheap Field SmallNat)
open Route (Pos addr site exchange reflOp central)
variable {n B C D m p r : Nat}

inductive Tag
  | none | neg | cx | ccx
  deriving DecidableEq

def tag : Slot p r → Tag
  | none => .none
  | some (.neg _) => .neg
  | some (.cx _ _) => .cx
  | some (.ccx _ _ _) => .ccx

/-- Wire 0 is always the target. Absent controls use 0. -/
def wire (q : Fin 3) : Slot p r → Nat
  | none => 0
  | some (.neg i) => if q = 0 then i.val else 0
  | some (.cx a i) => if q = 0 then i.val else if q = 1 then a.val else 0
  | some (.ccx a b i) => if q = 0 then i.val else if q = 1 then a.val else b.val

def Readable (B : Nat) (g : State n → Slot p r) :=
  (∀ test : Tag → Bool, Cheap B (fun x => test (tag (g x)))) ∧
  ∀ q : Fin 3, Field B (fun x => wire q (g x))

theorem Readable.raise {g : State n → Slot p r} (hg : Readable B g)
    (h : B ≤ C) : Readable C g :=
  ⟨fun t => (hg.1 t).raise h, fun q => (hg.2 q).raise h⟩

theorem Readable.const (g : Slot p r) : Readable B (fun _ : State n => g) :=
  ⟨fun _ => ScanKit.fix n B _, fun _ => Field.const _⟩

/-- Cost for selecting a finite number of input wires by name. -/
def pickCost (m B : Nat) := B + m*(3*B+3)

theorem pointers (g : State n → Slot p r) (ptr : Fin m → State n → Nat)
    (sel : Fin 3 → State n → Fin m)
    (ht : ∀ f : Tag → Bool, Cheap B (fun x => f (tag (g x))))
    (hs : ∀ q i, Cheap B (fun x => decide (sel q x = i)))
    (hp : ∀ i, Field B (ptr i))
    (hw : ∀ q x, wire q (g x) = ptr (sel q x) x) :
    Readable (pickCost m B) g := by
  refine ⟨fun t => (ht t).raise (Nat.le_add_right _ _),?_⟩
  intro q
  have aux (j : Nat) (hj : j ≤ m) :
      Field (pickCost j B) (fun x => if (sel q x).val < j then ptr (sel q x) x else 0) := by
    induction j with
    | zero => simpa using (Field.const (B:=pickCost 0 B) (n:=n) 0)
    | succ j ih =>
      let i : Fin m := ⟨j,hj⟩
      have h := Field.mux (hs q i) (hp i) (ih (by omega))
      apply (h.raise (show _ ≤ pickCost (j+1) B by
        unfold pickCost; rw [Nat.succ_mul j]; omega)).congr
      intro x
      by_cases he : sel q x = i
      · simp [he,i]
      · have hne : (sel q x).val ≠ j := fun e => he (Fin.ext e)
        simp only [he,decide_false,Bool.false_eq_true,↓reduceIte]
        by_cases h' : (sel q x).val < j
        · rw [ite_eq_left h',ite_eq_left (by omega)]
        · rw [ite_eq_right h',ite_eq_right (by omega)]
  exact (aux m (Nat.le_refl _)).congr (fun x => by rw [ite_eq_left (sel q x).isLt,hw])

/-- Arbitrary observations of a single output letter. -/
def Visible (B : Nat) (u : State n → Op) :=
  ∀ test : Op → Bool, Cheap B (fun x => test (u x))

variable {f g j : State n → Nat} {u v : State n → Op}

theorem Visible.const (g : Op) : Visible B (fun _ : State n => g) :=
  fun _ => ScanKit.fix n B _

theorem Visible.raise (h : Visible B u) (hB : B ≤ C) : Visible C u :=
  fun t => (h t).raise hB

theorem Visible.congr (h : Visible B u) (he : ∀ x, u x = v x) : Visible B v :=
  funext he ▸ h

def mix (d a b : Nat) := (d+a+1)+(d+b+1)+1

theorem Visible.split {q : State n → Bool} (hq : Cheap D q)
    (hu : Visible B u) (hv : Visible C v) :
    Visible (mix D B C) (fun x => if q x then u x else v x) := by
  intro t
  exact (hq.split (hu t) (hv t)).congr (fun x => by cases he : q x <;> simp [he])

def eqCost (B : Nat) := 2*(B+6)+1

theorem same (e : Fin n) (hf : Field B f) (hg : Field B g)
    (fs : SmallNat f) (gs : SmallNat g) :
    Cheap (eqCost B) (fun x => decide (f x = g x)) := by
  simpa only [Nat.max_self,eqCost] using hf.eq hg e fs gs

theorem smaller (e : Fin n) (hf : Field B f) (hg : Field B g)
    (fs : SmallNat f) (gs : SmallNat g) :
    Cheap (B+6) (fun x => decide (f x < g x)) := by
  simpa only [Nat.max_self] using hf.lt hg e fs gs

def tableCost (m B C : Nat) := C + m*(2*eqCost B+C+3)

/-- Small fixed tables, with an arbitrary default when the index is large. -/
theorem table (e : Fin n) (hf : Field B f) (fs : SmallNat f)
    (mh : m ≤ 2^n) (rows : Nat → State n → Op)
    (ht : ∀ i < m, Visible C (rows i)) :
    Visible (tableCost m B C) (fun x => if f x < m then rows (f x) x else .nop) := by
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero,↓reduceIte]
    exact Visible.const _
  | succ m ih =>
    have hm := same e hf (Field.const m) fs (fun _ => mh)
    have h := Visible.split hm (ht m (Nat.lt_succ_self _))
      (ih (by omega) (fun i hi => ht i (by omega)))
    apply (h.raise (show _ ≤ tableCost (m+1) B C by
      unfold tableCost mix; rw [Nat.succ_mul m]; omega)).congr
    intro x
    by_cases he : f x = m
    · simp [he]
    · simp only [he,decide_false,Bool.false_eq_true,↓reduceIte]
      by_cases h' : f x < m
      · rw [ite_eq_left h',ite_eq_left (by omega)]
      · rw [ite_eq_right h',ite_eq_right (by omega)]

/-- Consequences of the address width. No separate fit condition on
    target/control locations, constants, or reflection counts is needed. -/
theorem room (hr : r < 10*3^p) (hn : d p ≤ n) :
    4*(Route.n p r) < 2^n ∧ 64+r+2*(3^p-1) < Route.n p r ∧
    64 < Route.n p r := by
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have h3 : 3^p ≤ 2^(2*p) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  rw [d,Nat.pow_add] at h
  unfold Route.n Carry.size Carry.rest
  omega

def visitCost (B : Nat) := mix (eqCost B) B (mix (B+6) B (mix B B B))

/-- Test the actual reflected walk without a variable-length simulation. -/
theorem visit_visible (e : Fin n) (hf : Field B f) (hf4 : ∀ x, 4*f x < 2^n)
    (hj : Field B j) (js : SmallNat j) (h : Port) (u : Pin) (t : Bool) :
    Visible (visitCost B) (fun x => visitAt h u t (f x) (j x)) := by
  have hs : SmallNat (fun x => f x * 2^1) := by
    intro x; have := hf4 x; dsimp; omega
  have hs' : SmallNat (fun x => f x * 2^2) := by
    intro x; have := hf4 x; dsimp; omega
  have he := same e hj (hf.mul 1) js hs
  have hl := smaller e (hf.mul 2) hj hs' js
  have hp : Visible (mix B B B) (fun x => reflOp t (decide (j x % 2 = 0))) := by
    apply (Visible.split (hj 0) (Visible.const (B:=B) (reflOp t false))
      (Visible.const (B:=B) (reflOp t true))).congr
    intro x
    have hh : (!BinaryScan.bit (j x) 0) = decide (j x % 2 = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp [BinaryScan.bit]
    rw [← hh]
    cases BinaryScan.bit (j x) 0 <;> rfl
  apply (Visible.split he (Visible.const (B:=B) (.swap (.y h) u))
    (Visible.split hl (Visible.const (B:=B) .nop) hp)).congr
  intro x
  simp only [visitAt,decide_eq_true_eq,show 2^1 = 2 by rfl,show 2^2 = 4 by rfl,
    Nat.mul_comm (f x)]
  split
  · rfl
  · by_cases ht : 4*f x < j x
    · rw [ite_eq_left ht,ite_eq_right (by omega)]
    · rw [ite_eq_right ht,ite_eq_left (by omega)]

def portAt (h : Port) (i j : Nat) : Op :=
  if hi : i < 64 then accessAt h (.y ⟨i,hi⟩ : Pos 0 0) j else .nop

def numeric (p r : Nat) (h : Port) (i j : Nat) : Op :=
  if i < 64 then portAt h i j
  else if i < 64+r then visitAt h .head true (i-64) j
  else if i < 64+r+(3^p-1) then visitAt h .lo false (i-(64+r)) j
  else if i < 64+r+2*(3^p-1) then visitAt h .hi false (i-(64+r+(3^p-1))) j
  else if i = 64+r+2*(3^p-1) then visitAt h .hi false (3^p-1) j
  else visitAt h .lo false (3^p-1) j

theorem numeric_eq (h : Port) (w : Pos p r) (j : Nat) :
    numeric p r h (addr w).val j = accessAt h w j := by
  conv => rhs; rw [← Route.site_addr w]
  generalize addr w = i
  unfold numeric Route.site
  by_cases hy : i.val < 64
  · simp [hy,portAt,accessAt]
  by_cases ht : i.val < 64+r
  · simp [hy,ht,accessAt]
  by_cases hl : i.val < 64+r+(3^p-1)
  · simp [hy,ht,hl,accessAt]
  by_cases hh : i.val < 64+r+2*(3^p-1)
  · simp [hy,ht,hl,hh,accessAt]
  simp only [hy,ht,hl,hh,↓reduceDIte,↓reduceIte]
  by_cases hm : i.val = 64+r+2*(3^p-1) <;> simp [hm,accessAt]

def portCost (B : Nat) := tableCost 64 B (mix (eqCost B) B B)

theorem port_visible (e : Fin n) (cap : 64 < 2^n) (hf : Field B f) (fs : SmallNat f)
    (hj : Field B j) (js : SmallNat j) (h : Port) :
    Visible (portCost B) (fun x => portAt h (f x) (j x)) := by
  have hz := same e hj (Field.const 0) js (fun _ => Nat.two_pow_pos _)
  have hp (i : Nat) (hi : i < 64) :
      Visible (mix (eqCost B) B B) (fun x => portAt h i (j x)) := by
    simp only [portAt,hi,↓reduceDIte,accessAt]
    by_cases he : h = (⟨i,hi⟩ : Port)
    · simp only [he,↓reduceIte]
      exact Visible.const _
    simp only [he,↓reduceIte]
    apply (Visible.split hz (Visible.const (B:=B) (.swap (.y h) (.y ⟨i,hi⟩)))
      (Visible.const (B:=B) .nop)).congr
    intro x
    simp
  apply (table e hf fs (Nat.le_of_lt cap) (fun i x => portAt h i (j x)) hp).congr
  intro x
  split
  · rfl
  next hn => simp [portAt,hn]

def accessCost (B : Nat) :=
  let v := visitCost (B+6)
  let l := mix (eqCost B) v v
  let a := mix (B+6) v l
  let b := mix (B+6) v a
  let c := mix (B+6) v b
  mix (B+6) (portCost B) c

theorem numeric_visible (hr : r < 10*3^p) (hn : d p ≤ n)
    (hf : Field B f) (ht : ∀ x, f x < Route.n p r)
    (hj : Field B j) (js : SmallNat j) (h : Port) :
    Visible (accessCost B) (fun x => numeric p r h (f x) (j x)) := by
  let e : Fin n := ⟨0,by unfold d at hn; omega⟩
  obtain ⟨hc,hu,hl⟩ := room hr hn
  have hs : SmallNat f := by intro x; have := ht x; omega
  have lt (c : Nat) (hp : c < Route.n p r) :=
    smaller e hf (Field.const c) hs (fun _ => by omega)
  have eq := same e hf (Field.const (64+r+2*(3^p-1))) hs (fun _ => by omega)
  have sv (c : Nat) (hp : c < Route.n p r) (u : Pin) (t : Bool) :
      Visible (visitCost (B+6)) (fun x => visitAt h u t (f x-c) (j x)) := by
    have hd := hf.sub (Field.const (B:=B) c) e hs (fun _ => by omega)
    rw [Nat.max_self] at hd
    refine visit_visible e hd ?_ (hj.raise (by omega)) js h u t
    intro x
    have := ht x
    omega
  have last (u : Pin) :
      Visible (visitCost (B+6)) (fun x => visitAt h u false (3^p-1) (j x)) :=
    visit_visible e (Field.const _) (fun _ => by omega) (hj.raise (by omega)) js h u false
  have op := Visible.split (lt 64 hl) (port_visible e (by omega) hf hs hj js h)
    (Visible.split (lt (64+r) (by omega)) (sv 64 hl .head true)
      (Visible.split (lt (64+r+(3^p-1)) (by omega)) (sv (64+r) (by omega) .lo false)
        (Visible.split (lt (64+r+2*(3^p-1)) hu) (sv (64+r+(3^p-1)) (by omega) .hi false)
          (Visible.split eq (last .hi) (last .lo)))))
  exact op.congr (fun x => by simp only [numeric,decide_eq_true_eq])

/-- Physical coordinates are tracked by their *original* addresses.
    Port exchanges move later controls, even when these start as ports. -/
def Location (B : Nat) (w : State n → Pos p r) :=
  Field B (fun x => (addr (w x)).val)

theorem Location.raise {w : State n → Pos p r} (hw : Location B w) (h : B ≤ C) :
    Location C w := Field.raise hw h

theorem Location.access (hr : r < 10*3^p) (hn : d p ≤ n) {w : State n → Pos p r}
    (hw : Location B w) (hj : Field B j) (js : SmallNat j) (h : Port) :
    Visible (accessCost B) (fun x => accessAt h (w x) (j x)) :=
  (numeric_visible hr hn hw (fun x => (addr (w x)).isLt) hj js h).congr
    (fun x => numeric_eq h (w x) (j x))

def swapCost (B : Nat) := mix (eqCost B) B (mix (eqCost B) B B)

theorem Location.swap (hr : r < 10*3^p) (hn : d p ≤ n)
    {w v : State n → Pos p r} (hw : Location B w) (hv : Location B v) (h : Port) :
    Location (swapCost B) (fun x => exchange (.y h) (w x) (v x)) := by
  let e : Fin n := ⟨0,by unfold d at hn; omega⟩
  have hc := (room hr hn).1
  have small (u : State n → Pos p r) : SmallNat (fun x => (addr (u x)).val) := by
    intro x
    have := (addr (u x)).isLt
    dsimp
    omega
  let y : Pos p r := .y h
  have hy : Location B (fun _ : State n => y) := Field.const _
  have h1 := same e hy hv (small _) (small _)
  have h2 := same e hw hv (small _) (small _)
  have eq (a b : Pos p r) : (addr a).val = (addr b).val ↔ a = b := by
    constructor
    · intro he
      simpa only [Route.site_addr] using congrArg (site p r) (Fin.ext he : addr a = addr b)
    · intro he; rw [he]
  apply (Field.mux h1 hw (Field.mux h2 hy hv)).congr
  intro x
  simp only [Route.exchange,decide_eq_true_eq,eq,y]
  split <;> first | rfl | split <;> rfl

def atWire (q : Fin 3) : Slot p r → Pos p r
  | none => .y 0
  | some (.neg i) => if q = 0 then site p r i else .y 0
  | some (.cx a i) => if q = 0 then site p r i else if q = 1 then site p r a else .y 0
  | some (.ccx a b i) => if q = 0 then site p r i else if q = 1 then site p r a else site p r b

theorem addr_wire (q : Fin 3) (g : Slot p r) : (addr (atWire q g)).val = wire q g := by
  cases g with
  | none => rfl
  | some g =>
    cases g <;> simp only [atWire,wire] <;> (repeat' split) <;>
      first | rfl | rw [Route.addr_site]

variable {G : State n → Slot p r}

theorem Readable.location (hg : Readable B G) (q : Fin 3) :
    Location B (fun x => atWire q (G x)) :=
  (hg.2 q).congr (fun _ => (addr_wire _ _).symm)

def arm0 (g : Slot p r) := atWire 0 g
def arm1 (g : Slot p r) := exchange (.y 0) (arm0 g) (atWire 1 g)
def arm2 (g : Slot p r) :=
  exchange (.y 1) (arm1 g) (exchange (.y 0) (arm0 g) (atWire 2 g))

def armCost (B : Nat) := swapCost (swapCost B)

theorem Readable.arms (hr : r < 10*3^p) (hn : d p ≤ n) (hg : Readable B G) :
    Location (armCost B) (fun x => arm0 (G x)) ∧
    Location (armCost B) (fun x => arm1 (G x)) ∧
    Location (armCost B) (fun x => arm2 (G x)) := by
  have h0 := hg.location 0
  have h1 := h0.swap hr hn (hg.location 1) 0
  have h2 := h0.swap hr hn (hg.location 2) 0
  refine ⟨h0.raise ?_,h1.raise ?_,h1.swap hr hn h2 1⟩ <;>
    unfold armCost swapCost mix eqCost <;> omega

def center : Tag → Op
  | .none => .nop
  | .neg => central (.neg 0)
  | .cx => central (.cx 1 0)
  | .ccx => central (.ccx 1 2 0)

def active0 : Tag → Bool
  | .none => false
  | _ => true

def active1 : Tag → Bool
  | .cx | .ccx => true
  | _ => false

def active2 : Tag → Bool
  | .ccx => true
  | _ => false

def pick (f : Tag → Bool) (h : Port) (w : Slot p r → Pos p r)
    (g : Slot p r) (j : Nat) : Op :=
  if f (tag g) then accessAt h (w g) j else .nop

def rows (g : Slot p r) (j : Nat) : List Op :=
  let a := pick active0 0 arm0 g j
  let b := pick active1 1 arm1 g j
  let c := pick active2 2 arm2 g j
  [a,b,c,if j = 0 then center (tag g) else .nop,c,b,a,.nop]

theorem rows_eq (g : Slot p r) (j : Nat) :
    (parts p r g).map (fun q => partAt q j) = rows g j := by
  cases g with
  | none => cases j <;> rfl
  | some g => cases g <;> rfl

theorem lookup_eq (g : Slot p r) (j : Nat) :
    lookup p r g j = ((rows g (j % stride p))[j / stride p]?).getD .nop := by
  rw [← rows_eq,List.getElem?_map]
  cases g with
  | none =>
    cases he : (parts p r none)[j / stride p]? with
    | none => rfl
    | some q =>
      have hm := List.mem_of_getElem? he
      have hi : q = .idle := by simpa [parts,AlignedRoute.plan] using hm
      rw [hi]
      rfl
  | some g =>
    simp only [lookup]
    cases (parts p r (some g))[j / stride p]? <;> rfl

def armRead (B : Nat) := mix B (accessCost (armCost B)) B
def centerRead (B : Nat) := mix (eqCost B) B B
def rowCost (B : Nat) := max (armRead B) (centerRead B)

theorem row_visible (hr : r < 10*3^p) (hn : d p ≤ n) (hg : Readable B G)
    (hj : Field B j) (js : SmallNat j) (i : Nat) (hi : i < 8) :
    Visible (rowCost B) (fun x => ((rows (G x) (j x))[i]?).getD .nop) := by
  have hw : B ≤ armCost B := by unfold armCost swapCost mix eqCost; omega
  have h (f : Tag → Bool) (h : Port) (w : Slot p r → Pos p r)
      (loc : Location (armCost B) (fun x => w (G x))) :
      Visible (rowCost B) (fun x => pick f h w (G x) (j x)) :=
    (Visible.split (hg.1 f) (loc.access hr hn (hj.raise hw) js h)
      (Visible.const (B:=B) .nop)).raise (Nat.le_max_left _ _)
  obtain ⟨h0,h1,h2⟩ := hg.arms hr hn
  have ha := h active0 0 arm0 h0
  have hb := h active1 1 arm1 h1
  have hc := h active2 2 arm2 h2
  let e : Fin n := ⟨0,by unfold d at hn; omega⟩
  have cen : Visible B (fun x => center (tag (G x))) :=
    fun test => hg.1 (fun t => test (center t))
  have hz := same e hj (Field.const 0) js (fun _ => Nat.two_pow_pos _)
  have hd : Visible (rowCost B) (fun x => if j x = 0 then center (tag (G x)) else .nop) := by
    apply ((Visible.split hz cen (Visible.const (B:=B) .nop)).raise
      (show centerRead B ≤ rowCost B from Nat.le_max_right _ _)).congr
    intro x
    simp
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact hc
  · exact hb
  · exact ha
  · exact Visible.const _

def cost (B : Nat) := tableCost 8 B (rowCost B)

/-- The bound depends only on the gate/offset query budget. The domain
    of the offset includes the values beyond the slot; they read as .nop. -/
theorem lookup_cheap (hr : r < 10*3^p) (hn : d p ≤ n) (hg : Readable B G)
    (hj : Field B j) (hs : SmallNat j) (test : Op → Bool) :
    Cheap (cost B) (fun x => test (lookup p r (G x) (j x))) := by
  let e : Fin n := ⟨0,by unfold d at hn; omega⟩
  have h8 : 8 ≤ 2^n := by have := room hr hn; omega
  let block := fun x => j x / stride p
  let lo := fun x => j x % stride p
  let action := fun (i : Nat) x => ((rows (G x) (lo x))[i]?).getD Op.nop
  have hv := table e (hj.shift (2*p+6)) (hs.shift (2*p+6)) h8 action
    (row_visible hr hn hg (hj.clip _) (hs.clip _))
  apply (hv test).congr
  intro x
  rw [lookup_eq]
  change test (if block x < 8 then action (block x) x else .nop) =
    test (((rows (G x) (lo x))[block x]?).getD .nop)
  split
  · rfl
  next h =>
    have hl : (rows (G x) (lo x)).length ≤ block x := Nat.le_of_not_lt h
    rw [List.getElem?_eq_none hl]
    rfl

theorem Readable.congr {G' : State n → Slot p r} (hg : Readable B G)
    (h : ∀ x, G x = G' x) : Readable B G' := funext h ▸ hg

theorem Readable.mux {G' : State n → Slot p r} {q : State n → Bool}
    (hq : Cheap D q) (hg : Readable B G) (hg' : Readable C G') :
    Readable (mix D B C) (fun x => if q x then G x else G' x) := by
  constructor
  · intro t
    exact (hq.split (hg.1 t) (hg'.1 t)).congr (fun x => by cases he : q x <;> simp [he])
  · intro i
    exact (Field.mux hq (hg.2 i) (hg'.2 i)).congr (fun x => by cases he : q x <;> simp [he])

theorem slot_cheap (hr : r < 10*3^p) (hn : d p ≤ n) (hg : Readable B G)
    (hj : Field B j) (hs : SmallNat j) (test : Op → Bool) :
    Cheap (cost B) (fun x => test (((AlignedRoute.slot p r (G x))[j x]?).getD .nop)) :=
  (lookup_cheap hr hn hg hj hs test).congr (fun x => by rw [AlignedRoute.slot_at hr])

theorem word_cheap (hr : r < 10*3^p) (hn : d p ≤ n)
    (w : State n → Borrow.Word (Fin (Route.n p r)))
    (hg : Readable B (fun x => (w x)[j x / 2^(d p)]?))
    (hj : Field B j) (hs : SmallNat j) (test : Op → Bool) :
    Cheap (cost B) (fun x => test (((AlignedRoute.word p r (w x))[j x]?).getD .nop)) :=
  (lookup_cheap hr hn hg (hj.clip (d p)) (hs.clip (d p)) test).congr
    (fun x => by rw [AlignedRoute.word_at hr])

#print axioms Readable.raise
#print axioms Readable.const
#print axioms pointers
#print axioms table
#print axioms room
#print axioms visit_visible
#print axioms numeric_eq
#print axioms port_visible
#print axioms numeric_visible
#print axioms Location.swap
#print axioms Readable.arms
#print axioms rows_eq
#print axioms lookup_eq
#print axioms row_visible
#print axioms lookup_cheap
#print axioms Readable.congr
#print axioms Readable.mux
#print axioms slot_cheap
#print axioms word_cheap

end ReturnFocus.AlignedScan
