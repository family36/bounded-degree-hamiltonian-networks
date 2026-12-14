prelude
import ClockCycle
import Ring
import Guard
import Init.Data.Fin.Fold
import Init.Data.List.OfFn
import Init.Data.List.TakeDrop

/-!
Arithmetic kernel of the initial counter.  The input consists entirely of physical bits.
The proof includes the corrected ring on arbitrary AND taps, the sequence of
double transpositions turning it into the top carry, all remaining carries,
and the cyclic change of origin.  It does not compile the resulting macro
operations into the fixed instruction alphabet.
-/
namespace ReturnFocus.Carry
open ClockCycle
open Ring (bitXor)

variable {n k m : Nat}

/-! In-place operations are applied in decreasing order of significance.
Wire 0 is least significant, as in ClockCycle. -/

/-- The guard only refers to strictly lower wires. -/
def below (i : Fin n) (x : State n) : Bool :=
  decide (∀ j : Fin n, j.val < i.val → x j = true)

theorem below_iff (i : Fin n) (x : State n) :
    below i x = true ↔ ∀ j : Fin n, j.val < i.val → x j = true := by
  simp only [below,decide_eq_true_eq]

theorem below_congr {x y : State n} (i : Fin n)
    (h : ∀ j : Fin n, j.val < i.val → x j = y j) : below i x = below i y := by
  rw [Bool.eq_iff_iff, below_iff, below_iff]
  exact ⟨fun a j hj => (h j hj).symm.trans (a j hj),
         fun a j hj => (h j hj).trans (a j hj)⟩

theorem below_succ (i : Fin n) (x : State (n+1)) :
    below i.succ x = (x 0 && below i (fun j => x j.succ)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, below_iff, below_iff, Fin.forall_fin_succ]
  simp

theorem increment_cons (x : State (n+1)) :
    let t : State n := fun i => x i.succ
    increment (n+1) x 0 = !x 0 ∧
    ∀ i : Fin n, increment (n+1) x i.succ = if x 0 then increment n t i else t i := by
  dsimp only
  have h (i : Fin n) : bits n (value n (fun j => x j.succ)) i = x i.succ :=
    congrFun (bits_value n _) i
  change bits (n+1) ((value (n+1) x + 1) % 2^(n+1)) 0 = _ ∧
    ∀ i : Fin n, bits (n+1) ((value (n+1) x + 1) % 2^(n+1)) i.succ = _
  rw [bits, value, Nat.pow_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self]
  constructor
  · cases x 0 <;> simp <;> omega
  · intro i
    cases e : x 0 with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have hd (a : Nat) : (2*a + 1) / 2 = a := by omega
      rw [hd, Nat.mod_eq_of_lt (value_lt n _), h]
    | true =>
      simp only [ite_true]
      have hd (a : Nat) : (2*a + 1 + 1) / 2 = a+1 := by omega
      rw [hd]
      rfl

theorem increment_wire (x : State n) (i : Fin n) :
    increment n x i = bitXor (x i) (below i x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [(increment_cons x).1]
      have h : below 0 x = true := (below_iff _ _).mpr (by intro j hj; exact False.elim (Nat.not_lt_zero _ hj))
      rw [h]; rfl
    | succ i =>
      rw [(increment_cons x).2, ih, below_succ]
      cases x 0 <;> rfl

def flip (i : Fin n) (x : State n) : State n :=
  fun j => if j = i then bitXor (x i) (below i x) else x j

/-- First update wire k, then do k-1,...,0.  Thus the proof must account
for actual control values after all preceding writes. -/
def descend : (k : Nat) → k ≤ n → State n → State n
  | 0, _, x => x
  | k+1, hk, x => descend k (Nat.le_of_lt hk) (flip ⟨k,hk⟩ x)

theorem descend_wire (k : Nat) (hk : k ≤ n) (x : State n) (i : Fin n) :
    descend k hk x i = if i.val < k then bitXor (x i) (below i x) else x i := by
  induction k generalizing x with
  | zero => simp only [descend,Nat.not_lt_zero,ite_false]
  | succ k ih =>
    rw [descend, ih]
    by_cases hl : i.val < k
    · have e : i ≠ ⟨k,hk⟩ := by intro e; rw [e] at hl; exact Nat.lt_irrefl k hl
      have eq : below i (flip ⟨k,hk⟩ x) = below i x := by
        apply below_congr
        intro j hj
        have ne : j ≠ ⟨k,hk⟩ := by intro h; rw [h] at hj; exact Nat.lt_asymm hl hj
        simp only [flip, ne, ite_false]
      rw [ite_eq_left hl, ite_eq_left (Nat.lt_succ_of_lt hl), eq]
      simp only [flip,e,ite_false]
    · rw [ite_eq_right hl]
      by_cases he : i = ⟨k,hk⟩
      · subst i
        simp [flip]
      · have hi : ¬ i.val < k+1 := fun h => he (Fin.ext (by dsimp; omega))
        simp only [flip,he,hi,ite_false]

theorem descending_increment (x : State n) : descend n (Nat.le_refl _) x = increment n x := by
  funext i
  rw [descend_wire, ite_eq_left i.isLt, increment_wire]

/-! Explicit double transpositions for the lower gates. -/

def swap {X : Type} [DecidableEq X] (a b x : X) : X :=
  if x = a then b else if x = b then a else x

abbrev Pair := Bool × Bool

def paired (x : Pair) : Pair :=
  swap (false,false) (true,false) (swap (false,true) (true,true) x)

theorem paired_eq (b c : Bool) : paired (b,c) = (!b,c) := by
  cases b <;> cases c <;> rfl

/-- The higher wire is unrestricted; the guard is independent of both
operands. The other wires are untouched. -/
theorem lower_gate (i j : Fin n) (hij : i.val < j.val) (x : State n) :
    ((flip i x i,flip i x j) = if below i x then paired (x i,x j) else (x i,x j)) ∧
    (∀ t, t ≠ i → flip i x t = x t) ∧
    (∀ y : State n, (∀ t, t ≠ i → t ≠ j → x t = y t) → below i x = below i y) := by
  have ne : j ≠ i := fun e => Nat.ne_of_gt hij (congrArg Fin.val e)
  refine ⟨?_, fun t h => by simp only [flip,h,ite_false], ?_⟩
  · simp only [flip,ne,ite_false,ite_true,paired_eq]
    cases below i x <;> rfl
  · intro y h
    apply below_congr
    intro t ht
    exact h t (fun e => Nat.ne_of_lt ht (congrArg Fin.val e))
      (fun e => Nat.ne_of_lt (Nat.lt_trans ht hij) (congrArg Fin.val e))

/-! Layout of k independent port/tape bits and m+1 two-bit cells.
The last cell's *low* wire is the overall most significant wire.
A pair is always written (cell low, cell high). -/

structure Data (k m : Nat) where
  aux : State k
  rows : Fin m → Pair
  mate : Bool
  top : Bool

abbrev rest (k m : Nat) := k + (m+m) + 1
abbrev size (k m : Nat) := rest k m + 1

def join (x : State k) (y : State m) : State (k+m) :=
  Fin.addCases (motive := fun _ => Bool) x y

def left (x : State (k+m)) : State k := fun i => x (i.castAdd m)
def right (x : State (k+m)) : State m := fun i => x (i.natAdd k)

@[simp] theorem left_join (x : State k) (y : State m) : left (join x y) = x := by
  funext i; simp only [left,join,Fin.addCases_left]

@[simp] theorem right_join (x : State k) (y : State m) : right (join x y) = y := by
  funext i; simp only [right,join,Fin.addCases_right]

@[simp] theorem join_split (x : State (k+m)) :
    join (left (k:=k) (m:=m) x) (right x) = x := by
  funext i
  cases i using Fin.addCases <;> simp only [join,left,right,Fin.addCases_left,Fin.addCases_right]

def snoc (x : State n) (b : Bool) : State (n+1) :=
  Fin.lastCases (motive := fun _ => Bool) b x

def init (x : State (n+1)) : State n := fun i => x i.castSucc

@[simp] theorem snoc_last (x : State n) (b : Bool) : snoc x b (Fin.last n) = b := by
  simp only [snoc,Fin.lastCases_last]

@[simp] theorem snoc_init (x : State n) (b : Bool) : init (snoc x b) = x := by
  funext i; simp only [init,snoc,Fin.lastCases_castSucc]

@[simp] theorem init_last (x : State (n+1)) : snoc (init x) (x (Fin.last n)) = x := by
  funext i
  cases i using Fin.lastCases <;> simp only [snoc,init,Fin.lastCases_last,Fin.lastCases_castSucc]

def pack (d : Data k m) : State (size k m) :=
  snoc (snoc (join d.aux (join (fun j => (d.rows j).1) (fun j => (d.rows j).2)))
       d.mate) d.top

def unpack (x : State (size k m)) : Data k m :=
  let t := init (init x)
  let u := right (k:=k) (m:=m+m) t
  ⟨left t, fun i => (left u i,right u i),init x (Fin.last _),x (Fin.last _)⟩

@[simp] theorem unpack_pack (d : Data k m) : unpack (pack d) = d := by
  simp only [unpack,pack,snoc_last,snoc_init,left_join,right_join]

@[simp] theorem pack_unpack (x : State (size k m)) : pack (unpack (k:=k) (m:=m) x) = x := by
  simp only [unpack,pack,join_split,init_last]

theorem all_join (x : State k) (y : State m) :
    (∀ i, join x y i = true) ↔ (∀ i, x i = true) ∧ (∀ i, y i = true) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [join,Fin.addCases_left] using h (i.castAdd m),
           fun i => by simpa only [join,Fin.addCases_right] using h (i.natAdd k)⟩
  · rintro ⟨hx,hy⟩ i
    cases i using Fin.addCases <;> simp only [join,Fin.addCases_left,Fin.addCases_right,hx,hy]

theorem all_snoc (x : State n) (b : Bool) :
    (∀ i, snoc x b i = true) ↔ (∀ i, x i = true) ∧ b = true := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [snoc,Fin.lastCases_castSucc] using h i.castSucc,
           by simpa only [snoc_last] using h (Fin.last _)⟩
  · rintro ⟨hx,hb⟩ i
    cases i using Fin.lastCases <;> simp only [snoc,Fin.lastCases_castSucc,Fin.lastCases_last,hx,hb]

theorem below_last (x : State n) (b : Bool) :
    below (Fin.last n) (snoc x b) = true ↔ ∀ i, x i = true := by
  rw [below_iff]
  constructor
  · intro h i
    simpa only [snoc,Fin.lastCases_castSucc] using h i.castSucc i.isLt
  · intro h i
    cases i using Fin.lastCases with
    | last => intro he; exact False.elim (Nat.lt_irrefl _ he)
    | cast j => intro _; simp only [snoc,Fin.lastCases_castSucc,h]

/-! Top carry: substitute 3 for nonzero, one cell at a time. -/

def nonzero (v : Pair) := v.1 || v.2
def three (v : Pair) := v.1 && v.2
def oneTwo (v : Pair) := bitXor v.1 v.2

def test (t : Nat) (j : Fin m) (v : Pair) : Bool :=
  if j.val < t then three v else nonzero v

def ones (x : State k) := decide (∀ j, x j = true)

def guard (t : Nat) (d : Data k m) :=
  (ones d.aux && decide (∀ j, test t j (d.rows j) = true)) && d.mate

/-- None of the four wires (row i, distinguished last row) is read here. -/
def external (i : Fin m) (d : Data k m) :=
  ones d.aux && decide (∀ j, j ≠ i → test i.val j (d.rows j) = true)

def toggle (d : Data k m) (b : Bool) : Data k m := { d with top := bitXor d.top b }

def patch (i : Fin m) (d : Data k m) :=
  toggle d ((external i d && oneTwo (d.rows i)) && d.mate)

def patchPair (v : Pair × Pair) :=
  swap ((true,false),(false,true)) ((true,false),(true,true))
    (swap ((false,true),(false,true)) ((false,true),(true,true)) v)

theorem patchPair_eq (v : Pair) (a b : Bool) :
    patchPair (v,(a,b)) = (v,(bitXor a (oneTwo v && b),b)) := by
  rcases v with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem patch_gate (i : Fin m) (d : Data k m) :
    let out := patch i d
    out.aux = d.aux ∧ out.rows = d.rows ∧
    (out.rows i,(out.top,out.mate)) =
      if external i d then patchPair (d.rows i,(d.top,d.mate))
      else (d.rows i,(d.top,d.mate)) := by
  refine ⟨rfl,rfl,?_⟩
  dsimp only [patch,toggle]
  rw [patchPair_eq]
  cases external i d <;> rfl

theorem guard_split (t : Nat) (i : Fin m) (lo : i.val ≤ t) (hi : t ≤ i.val+1)
    (d : Data k m) :
    guard t d = ((external i d && test t i (d.rows i)) && d.mate) := by
  have same (j : Fin m) (ne : j ≠ i) : test t j (d.rows j) = test i.val j (d.rows j) := by
    have a : j.val ≠ i.val := fun h => ne (Fin.ext h)
    have le : j.val < t ↔ j.val < i.val := by omega
    simp only [test,le]
  apply congrArg (fun b => b && d.mate)
  rw [Bool.eq_iff_iff]
  simp only [external,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨⟨h,fun j ne => (same j ne).symm.trans (h' j)⟩,h' i⟩
  · rintro ⟨⟨h,h'⟩,a⟩
    refine ⟨h,fun j => ?_⟩
    by_cases e : j = i
    · subst j; exact a
    · exact (same j e).trans (h' j e)

theorem patch_bit (a e b : Bool) (v : Pair) :
    bitXor (bitXor a ((e && nonzero v) && b)) ((e && oneTwo v) && b) =
      bitXor a ((e && three v) && b) := by
  rcases v with ⟨x,y⟩
  cases x <;> cases y <;> cases a <;> cases e <;> cases b <;> rfl

theorem patch_step (i : Fin m) (d : Data k m) :
    patch i (toggle d (guard i.val d)) = toggle d (guard (i.val+1) d) := by
  rw [guard_split i.val i (Nat.le_refl _) (Nat.le_succ _) d,
      guard_split (i.val+1) i (Nat.le_succ _) (Nat.le_refl _) d]
  simp only [test,Nat.lt_irrefl,Nat.lt_succ_self,ite_false,ite_true]
  exact congrArg (fun a => {d with top := a}) (patch_bit d.top (external i d) d.mate (d.rows i))

/-- Chronology is i=0,1,...,m-1. -/
def patches : (t : Nat) → t ≤ m → Data k m → Data k m
  | 0, _, d => d
  | t+1, ht, d => patch ⟨t,ht⟩ (patches t (Nat.le_of_lt ht) d)

theorem telescope (t : Nat) (h : t ≤ m) (d : Data k m) :
    patches t h (toggle d (guard 0 d)) = toggle d (guard t d) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [patches, ih]
    exact patch_step ⟨t,h⟩ d

theorem guard_last (d : Data k m) : guard m d = below (Fin.last _) (pack d) := by
  rw [Bool.eq_iff_iff]
  simp only [guard,ones,pack,below_last,all_snoc,all_join,Bool.and_eq_true,decide_eq_true_eq]
  have full (j : Fin m) : test m j (d.rows j) = three (d.rows j) := ite_eq_left j.isLt
  simp only [full,three,Bool.and_eq_true,forall_and]

theorem pack_toggle (d : Data k m) :
    pack (toggle d (guard m d)) = flip (Fin.last _) (pack d) := by
  rw [guard_last]
  funext i
  cases i using Fin.lastCases with
  | last => simp only [flip,pack,toggle,snoc_last,ite_true]
  | cast j =>
    have ne : j.castSucc ≠ Fin.last _ := fun e => Nat.ne_of_lt j.isLt (congrArg Fin.val e)
    simp only [flip,ne,ite_false,pack,toggle,snoc,Fin.lastCases_castSucc]

def finish (d : Data k m) : State (size k m) :=
  descend (rest k m) (Nat.le_succ _) (pack (patches m (Nat.le_refl _) d))

theorem finish_guard (d : Data k m) :
    finish (toggle d (guard 0 d)) = increment _ (pack d) := by
  rw [finish, telescope, pack_toggle, ← descending_increment]
  rfl

/-! Tap assignment.  Each of the k raw bits (ports and initial tape)
is assigned to any one edge.  Taps are conjunctions, including empty ones.
No edge fan-in restriction is needed for this arithmetic identity. -/
abbrev Assign (k m : Nat) := Fin k → Fin (m+1)

def tap (a : Assign k m) (x : State k) (i : Fin (m+1)) :=
  decide (∀ j, a j = i → x j = true)

def cell (a : Assign k m) (d : Data k m) (i : Fin m) : Ring.Cell :=
  ⟨tap a d.aux i.castSucc, Ring.decode (d.rows i)⟩

def raw (a : Assign k m) (d : Data k m) : Ring.State :=
  (List.ofFn (cell a d), ⟨tap a d.aux (Fin.last _),Ring.decode (d.top,d.mate)⟩)

theorem enabled_all (f : Fin m → Ring.Cell) :
    Ring.enabled (List.ofFn f) = true ↔ ∀ i, Ring.active (f i) = true := by
  induction m with
  | zero => simp [Ring.enabled]
  | succ m ih =>
    rw [List.ofFn_succ,Ring.enabled,Bool.and_eq_true,ih,Fin.forall_fin_succ]

theorem live_pair (b : Bool) (v : Pair) :
    Ring.live ⟨b,Ring.decode v⟩ = nonzero v := by
  rcases v with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem all_taps (a : Assign k m) (x : State k) :
    (∀ i, tap a x i = true) ↔ ones x = true := by
  simp only [tap,ones,decide_eq_true_eq]
  exact ⟨fun h j => h (a j) j rfl, fun h _ j _ => h j⟩

theorem raw_guard (a : Assign k m) (d : Data k m) :
    ((Ring.enabled (raw a d).1 && (raw a d).2.tap) &&
      (Ring.encode (raw a d).2.sym).2) = guard 0 d := by
  rw [Bool.eq_iff_iff]
  simp only [raw, Ring.encode_decode, guard, Bool.and_eq_true, enabled_all,
    cell,Ring.active,live_pair,decide_eq_true_eq,test,Nat.not_lt_zero,ite_false]
  constructor
  · rintro ⟨⟨h,hl⟩,hb⟩
    refine ⟨⟨(all_taps a d.aux).mp ?_,fun j => (h j).2⟩,hb⟩
    intro j
    cases j using Fin.lastCases with
    | last => exact hl
    | cast i => exact (h i).1
  · rintro ⟨⟨hx,hr⟩,hb⟩
    have h := (all_taps a d.aux).mpr hx
    exact ⟨⟨fun i => ⟨h _,hr i⟩,h _⟩,hb⟩

/-- Repack the actual symbols.  The out-of-range default is unreachable
on every raw state or intermediate step used below. -/
def readRow (xs : List Ring.Cell) (i : Fin m) : Pair :=
  Ring.encode (xs[i.val]?.getD ⟨false,none⟩).sym

def project (x : State k) (s : Ring.State) : Data k m :=
  ⟨x,readRow s.1,(Ring.encode s.2.sym).2,(Ring.encode s.2.sym).1⟩

theorem read_raw (a : Assign k m) (d : Data k m) : readRow (m:=m) (raw a d).1 = d.rows := by
  funext i
  simp only [raw,readRow,List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some,cell,
             Ring.encode_decode]

theorem project_raw (a : Assign k m) (d : Data k m) :
    project d.aux (raw a d) = d := by
  rw [project, read_raw]
  simp only [raw,Ring.encode_decode]

theorem raw_project (a : Assign k m) (d : Data k m) (s : Ring.State)
    (h : Ring.wiring s = Ring.wiring (raw a d)) :
    raw a (project d.aux s) = s := by
  have hp : s.1.map Ring.Cell.tap = (List.ofFn (cell a d)).map Ring.Cell.tap :=
    congrArg Prod.fst h
  have hl : s.1.length = m := by
    simpa only [List.length_map,List.length_ofFn] using congrArg List.length hp
  have ht : s.2.tap = tap a d.aux (Fin.last _) := congrArg Prod.snd h
  apply Prod.ext
  · change List.ofFn (cell a (project d.aux s)) = s.1
    apply List.ext_getElem (List.length_ofFn.trans hl.symm)
    intro i hi hj
    have he := congrArg (fun t => t[i]?) hp
    have lm : i < m := hl ▸ hj
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_ofFn,lm,
      dite_true,Option.map_some,Option.some.injEq,cell] at he
    rw [List.getElem_ofFn]
    simp only [cell,project,readRow,List.getElem?_eq_getElem hj,Option.getD_some,
      Ring.decode_encode,← he]
  · change Ring.Cell.mk (tap a d.aux (Fin.last _))
       (Ring.decode (Ring.encode s.2.sym)) = s.2
    rw [← ht,Ring.decode_encode]

/-! The three ring macros are called separately, unpacking the wires anew
and recomputing the tap conjunctions at each boundary. -/

def lift (a : Assign k m) (f : Ring.State → Ring.State) (d : Data k m) :=
  project (m:=m) d.aux (f (raw a d))

theorem raw_lift (a : Assign k m) (f : Ring.State → Ring.State)
    (h : ∀ s, Ring.wiring (f s) = Ring.wiring s) (d : Data k m) :
    raw a (lift a f d) = f (raw a d) :=
  raw_project a d _ (h _)

theorem B_wiring (s : Ring.State) : Ring.wiring (Ring.B s) = Ring.wiring s := by
  simp only [Ring.wiring,Ring.B,Ring.sweep_taps]

theorem invB_wiring (s : Ring.State) : Ring.wiring (Ring.invB s) = Ring.wiring s := by
  rw [← B_wiring (Ring.invB s),Ring.R_B]

theorem before_wiring (s : Ring.State) : Ring.wiring (Ring.before s) = Ring.wiring s := by
  unfold Ring.before
  split
  · exact invB_wiring _
  · rfl

def unbefore (s : Ring.State) := if Ring.uncut s then Ring.B s else s

theorem unbefore_wiring (s : Ring.State) : Ring.wiring (unbefore s) = Ring.wiring s := by
  unfold unbefore
  split
  · exact B_wiring _
  · rfl

theorem before_unbefore (s : Ring.State) : Ring.before (unbefore s) = s := by
  cases h : Ring.uncut s <;> simp only [Ring.before,unbefore,h,Ring.B_preserves_guard,
    Ring.L_B,Bool.false_eq_true,ite_true,ite_false]

theorem unbefore_before (s : Ring.State) : unbefore (Ring.before s) = s := by
  have hi : Ring.uncut (Ring.invB s) = Ring.uncut s := by
    rw [← Ring.B_preserves_guard (Ring.invB s),Ring.R_B]
  cases h : Ring.uncut s <;> simp only [Ring.before,unbefore,h,hi,Ring.R_B,
    Bool.false_eq_true,ite_true,ite_false]

theorem lift_before_unbefore (a : Assign k m) (d : Data k m) :
    lift a Ring.before (lift a unbefore d) = d := by
  rw [lift,raw_lift a unbefore unbefore_wiring,before_unbefore]
  exact project_raw a d

theorem lift_unbefore_before (a : Assign k m) (d : Data k m) :
    lift a unbefore (lift a Ring.before d) = d := by
  rw [lift,raw_lift a Ring.before before_wiring,unbefore_before]
  exact project_raw a d

/-- No assumed all-live-to-toggle equivalence. This is the exact Ring
isolation theorem applied to the data wires and their actual taps. -/
theorem isolated (a : Assign k m) (h : ∃ q : Nat, m = q+q) (d : Data k m) :
    lift a Ring.after (lift a Ring.R (lift a Ring.before d)) = toggle d (guard 0 d) := by
  have hw : Ring.oddWidth (raw a d) := by
    simp only [Ring.oddWidth, raw, List.length_ofFn]; exact h
  obtain ⟨hr,_,he⟩ := Ring.isolated_gate (raw a d) hw
  rw [raw_guard] at he
  rw [lift,raw_lift a Ring.R Ring.R_wiring,raw_lift a Ring.before before_wiring]
  rw [project,hr,read_raw,he]
  simp only [raw,Ring.encode_decode]
  rfl

/-- The unrotated product, starting with the pre-correction. -/
theorem ring_increment (a : Assign k m) (h : ∃ q : Nat, m = q+q) (d : Data k m) :
    finish (lift a Ring.after (lift a Ring.R (lift a Ring.before d))) = increment _ (pack d) := by
  rw [isolated a h, finish_guard]

/-! Change the starting phase to R.  No saved pattern, extra work bit,
or assumption that the data after the lower carries remain live. -/

def wires (a : Assign k m) (f : Ring.State → Ring.State) (x : State (size k m)) :=
  pack (lift a f (unpack x))

def enc (a : Assign k m) := wires a Ring.before
def dec (a : Assign k m) := wires a unbefore

theorem enc_dec (a : Assign k m) (x : State (size k m)) : enc a (dec a x) = x := by
  simp only [enc,dec,wires,unpack_pack,lift_before_unbefore,pack_unpack]

theorem dec_enc (a : Assign k m) (x : State (size k m)) : dec a (enc a x) = x := by
  simp only [enc,dec,wires,unpack_pack,lift_unbefore_before,pack_unpack]

def complete (k m : Nat) (x : State (size k m)) := finish (unpack (k:=k) (m:=m) x)

def tail (a : Assign k m) (x : State (size k m)) :=
  complete k m (wires a Ring.after (wires a Ring.R x))

theorem tail_enc (a : Assign k m) (h : ∃ q : Nat, m = q+q) (x : State (size k m)) :
    tail a (enc a x) = increment _ x := by
  simp only [tail,enc,complete,wires,unpack_pack,ring_increment a h,pack_unpack]

theorem rotated (a : Assign k m) (h : ∃ q : Nat, m = q+q) (x : State (size k m)) :
    enc a (tail a x) = enc a (increment _ (dec a x)) := by
  rw [← tail_enc a h (dec a x),enc_dec]

/-- FOUR MACRO instructions, not four letters of the fixed bounded-row
alphabet. In particular the entire lower sweep is a single macro here. -/
def macroOp (a : Assign k m) : Nat → State (size k m) → State (size k m)
  | 0 => wires a Ring.R
  | 1 => wires a Ring.after
  | 2 => complete k m
  | 3 => enc a
  | _+4 => fun x => x

def macroWord (a : Assign k m) (s : Nat) : Program s (size k m) :=
  fun i => macroOp a i.val

theorem macro_product (a : Assign k m) (s : Nat) (hs : 4 ≤ 2^s) (x : State (size k m)) :
    eval (macroWord a s) x = enc a (tail a x) := by
  let A := initial (Nat.two_pow_pos s) (macroWord a s)
  have step (j : Nat) (hj : j < 2^s) : A (j+1) x = macroOp a j (A j x) := by
    unfold A
    rw [initial]
    simp only [macroWord,address,Nat.mod_eq_of_lt hj]
  have first : A 4 x = enc a (tail a x) := by
    rw [step 3 hs,step 2 (by omega),step 1 (by omega),step 0 (by omega)]
    rfl
  have padded (j : Nat) (hj : 4 ≤ j) (hu : j ≤ 2^s) : A j x = enc a (tail a x) := by
    induction hj with
    | refl => exact first
    | @step i hi ih =>
      rw [step i hu,ih (by omega)]
      have idle (t : Nat) : macroOp a (t+4) = id := rfl
      rw [← Nat.sub_add_cancel hi,idle]
      rfl
  exact padded _ hs (Nat.le_refl _)

theorem macro_conjugacy (a : Assign k m) (h : ∃ q : Nat, m = q+q)
    (s : Nat) (hs : 4 ≤ 2^s) (x : State (size k m)) :
    eval (macroWord a s) x = enc a (increment _ (dec a x)) := by
  rw [macro_product a s hs, rotated a h]

theorem macro_tower (a : Assign k m) (h : ∃ q : Nat, m = q+q)
    (s : Nat) (hs : 4 ≤ 2^s) : Tower (macroWord a s) :=
  Tower.base _ (enc a) (dec a) (dec_enc a) (enc_dec a) (macro_conjugacy a h s hs)

theorem power_base (p ports tape s : Nat) (hs : 4 ≤ 2^s)
    (a : Assign (ports+tape) (3^p-1)) :
    size (ports+tape) (3^p-1) = 2*3^p+ports+tape ∧
    (∀ x, eval (macroWord a s) x = enc a (increment _ (dec a x))) ∧
    Good (macroWord a s) := by
  obtain ⟨q,hq⟩ := Ring.odd_power p
  have he : ∃ q : Nat, 3^p - 1 = q+q := ⟨q,by omega⟩
  exact ⟨by unfold size rest; omega, macro_conjugacy a he s hs,(macro_tower a he s hs).good⟩

/-! Realize the correction and carry *gates* by the actual commutator tree
of Guard. The interpreter below reads the selectors from the current
physical state after each leaf, not from an auxiliary saved copy. -/

structure Block (X α : Type) (q : Nat) where
  get : X → α
  put : X → α → X
  tests : X → State q
  keep : ∀ x, put x (get x) = x
  fetch : ∀ x y, get (put x y) = y
  last : ∀ x y z, put (put x y) z = put x z
  fixed : ∀ x y, tests (put x y) = tests x

namespace Block
variable {X α : Type} {q : Nat}

def readAt (u : Block X α q) (i : Nat) (x : X) :=
  if hi : i < q then u.tests x ⟨i,hi⟩ else true

theorem readAt_put (u : Block X α q) (i : Nat) (x : X) (y : α) :
    u.readAt i (u.put x y) = u.readAt i x := by
  simp only [readAt,u.fixed]

def run (u : Block X α q) : Guard.Word α → X → X
  | [], x => x
  | (j,v) :: w, x =>
    run u w (if u.readAt j x then u.put x (Guard.act v (u.get x)) else x)

theorem run_put (u : Block X α q) (w : Guard.Word α) (x : X) (y : α) :
    u.run w (u.put x y) = u.put x (Guard.run u.readAt x w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨j,v⟩
    rw [run,readAt_put,u.fetch,u.last,Guard.run]
    cases u.readAt j x <;> exact ih _

theorem run_eq (u : Block X α q) (w : Guard.Word α) (x : X) :
    u.run w x = u.put x (Guard.run u.readAt x w (u.get x)) := by
  have h := u.run_put w x (u.get x)
  rw [u.keep] at h
  exact h

theorem good_ones (u : Block X α q) (x : X) (h : Nat) (hq : q ≤ 2^h) :
    Guard.good u.readAt x h 0 = ones (u.tests x) := by
  rw [Bool.eq_iff_iff, Guard.good_interval]
  simp only [ones,decide_eq_true_eq,Nat.zero_add]
  constructor
  · intro ha i
    simpa only [readAt,i.isLt,dite_true] using
      ha i.val (Nat.zero_le _) (Nat.lt_of_lt_of_le i.isLt hq)
  · intro ha j _ _
    unfold readAt
    split
    · exact ha _
    · rfl

theorem tree_eval (u : Block X α q) (v : Guard.Frame α) (h : Nat) (hq : q ≤ 2^h) (x : X) :
    u.run (Guard.tree v h 0) x =
      if ones (u.tests x) then u.put x (Guard.act v (u.get x)) else x := by
  rw [run_eq,Guard.tree_semantics,good_ones u x h hq]
  cases ones (u.tests x) with
  | false => exact u.keep x
  | true => rfl

theorem compile (u : Block X α q) (v : Guard.Frame α) :
    ∃ w : Guard.Word α, w.length ≤ 4*(q+1)^2 ∧
      ∀ x, u.run w x = if ones (u.tests x) then u.put x (Guard.act v (u.get x)) else x := by
  obtain ⟨h,h₁,h₂⟩ := Guard.cover q
  refine ⟨Guard.tree v h 0,?_,u.tree_eval v h (Nat.le_of_lt h₁)⟩
  rw [Guard.tree_length]
  exact Guard.square_le _ _ h₂

end Block

/-! Four-wire realization of a top correction. -/
abbrev Four := Pair × Pair

def patchFrame : Guard.Frame Four where
  pt
    | .a => ((true,false),(false,true))
    | .b => ((true,false),(true,true))
    | .c => ((false,true),(false,true))
    | .d => ((false,true),(true,true))
    | .e => ((false,false),(false,false))
    | .f => ((false,false),(true,false))
  tag
    | ((true,false),(false,true)) => some .a
    | ((true,false),(true,true)) => some .b
    | ((false,true),(false,true)) => some .c
    | ((false,true),(true,true)) => some .d
    | ((false,false),(false,false)) => some .e
    | ((false,false),(true,false)) => some .f
    | _ => none
  decode := by intro i; cases i <;> rfl
  encode := by
    rintro ⟨⟨x,y⟩,a,b⟩ i h
    cases x <;> cases y <;> cases a <;> cases b <;> cases h <;> rfl

theorem patchFrame_eq (v : Four) : Guard.act patchFrame v = patchPair v := by
  rcases v with ⟨⟨x,y⟩,a,b⟩
  cases x <;> cases y <;> cases a <;> cases b <;> rfl

def patchBlock (k : Nat) (i : Fin m) : Block (Data k m) Four (k+m) where
  get d := (d.rows i,(d.top,d.mate))
  put d v := { d with rows := fun j => if j = i then v.1 else d.rows j,
                       top := v.2.1, mate := v.2.2 }
  tests d := join d.aux (fun j => if j = i then true else test i.val j (d.rows j))
  keep := by
    intro d
    have e : (fun j => if j = i then d.rows i else d.rows j) = d.rows := by
      funext j; by_cases h : j = i <;> simp [h]
    rw [e]
  fetch := by intro d v; simp
  last := by
    intro d v w
    have e : (fun j => if j = i then w.1 else if j = i then v.1 else d.rows j) =
        (fun j => if j = i then w.1 else d.rows j) := by
      funext j; by_cases h : j = i <;> simp [h]
    dsimp only
    rw [e]
  fixed := by
    intro d v
    apply congrArg (join d.aux)
    funext j; by_cases h : j = i <;> simp [h]

theorem patchBlock_guard (i : Fin m) (d : Data k m) :
    ones ((patchBlock k i).tests d) = external i d := by
  rw [Bool.eq_iff_iff]
  simp only [ones,patchBlock,all_join,external,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hx,hr⟩
    exact ⟨hx,fun j ne => by simpa only [ne,ite_false] using hr j⟩
  · rintro ⟨hx,hr⟩
    refine ⟨hx,fun j => ?_⟩
    split
    · rfl
    next h => exact hr j h

theorem patchBlock_eq (i : Fin m) (d : Data k m) :
    (if ones ((patchBlock k i).tests d)
    then (patchBlock k i).put d (Guard.act patchFrame ((patchBlock k i).get d)) else d) =
      patch i d := by
  rw [patchBlock_guard,patchFrame_eq]
  cases h : external i d with
  | false => rw [patch,h]; rfl
  | true =>
    have e : (fun j => if j = i then d.rows i else d.rows j) = d.rows := by
      funext j; by_cases he : j = i <;> simp [he]
    simp only [patchBlock,patchPair_eq,ite_true,e,patch,toggle,h,Bool.true_and]

theorem compile_patch (k : Nat) (i : Fin m) :
    ∃ w : Guard.Word Four, w.length ≤ 4*(k+m+1)^2 ∧
      ∀ d, (patchBlock k i).run w d = patch i d := by
  obtain ⟨w,hw,he⟩ := (patchBlock k i).compile patchFrame
  exact ⟨w,hw,fun d => (he d).trans (patchBlock_eq i d)⟩

/-! Three-wire realization of a nonzero lower carry. Include the immediately
preceding bit inside the block; the third, higher bit is unrestricted. -/

abbrev Three := Pair × Bool

def carryFrame : Guard.Frame Three where
  pt
    | .a => ((false,false),true)
    | .b => ((true,false),true)
    | .c => ((false,true),true)
    | .d => ((true,true),true)
    | .e => ((false,false),false)
    | .f => ((true,false),false)
  tag
    | ((false,false),true) => some .a
    | ((true,false),true) => some .b
    | ((false,true),true) => some .c
    | ((true,true),true) => some .d
    | ((false,false),false) => some .e
    | ((true,false),false) => some .f
    | _ => none
  decode := by intro i; cases i <;> rfl
  encode := by
    rintro ⟨⟨x,y⟩,b⟩ i h
    cases x <;> cases y <;> cases b <;> cases h <;> rfl

theorem carryFrame_eq (x y b : Bool) :
    Guard.act carryFrame ((x,y),b) = ((bitXor x b,y),b) := by
  cases x <;> cases y <;> cases b <;> rfl

structure Window (n : Nat) where
  t : Nat
  upper : Fin n
  lt : t+1 < upper.val

namespace Window

def mid (w : Window n) : Fin n := ⟨w.t+1,Nat.lt_trans w.lt w.upper.isLt⟩
def low (w : Window n) : Fin n := ⟨w.t,Nat.lt_trans (Nat.lt_succ_self _) w.mid.isLt⟩

def block (w : Window n) : Block (State n) Three w.t where
  get x := ((x w.mid,x w.upper),x w.low)
  put x v := fun j =>
    if j = w.mid then v.1.1 else if j = w.upper then v.1.2 else
    if j = w.low then v.2 else x j
  tests x := fun j => x ⟨j.val,Nat.lt_trans j.isLt w.low.isLt⟩
  keep := by
    intro x
    funext j
    split
    next h => rw [h]
    split
    next h => rw [h]
    split
    next h => rw [h]
    · rfl
  fetch := by
    intro x v
    have e₁ : w.upper ≠ w.mid := fun e => Nat.ne_of_gt w.lt (congrArg Fin.val e)
    have e₂ : w.low ≠ w.mid := fun e => Nat.ne_of_lt (Nat.lt_succ_self w.t) (congrArg Fin.val e)
    have e₃ : w.low ≠ w.upper :=
      fun e => Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self w.t) w.lt) (congrArg Fin.val e)
    simp only [e₁,e₂,e₃,ite_true,ite_false]
  last := by
    intro x v z
    funext j
    by_cases h : j = w.mid
    · simp only [h,ite_true]
    by_cases h' : j = w.upper
    · simp only [h',ite_true]
    by_cases h'' : j = w.low <;> simp only [h,h',h'',ite_true,ite_false]
  fixed := by
    intro x y
    funext j
    let u : Fin n := ⟨j.val,Nat.lt_trans j.isLt w.low.isLt⟩
    have e₁ : u ≠ w.mid := fun e => Nat.ne_of_lt (Nat.lt_succ_of_lt j.isLt) (congrArg Fin.val e)
    have e₂ : u ≠ w.upper :=
      fun e => Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_of_lt j.isLt) w.lt) (congrArg Fin.val e)
    have e₃ : u ≠ w.low := fun e => Nat.ne_of_lt j.isLt (congrArg Fin.val e)
    exact (ite_eq_right e₁).trans ((ite_eq_right e₂).trans (ite_eq_right e₃))

theorem block_guard (w : Window n) (x : State n) :
    below w.mid x = (ones (w.block.tests x) && x w.low) := by
  rw [Bool.eq_iff_iff,below_iff,Bool.and_eq_true]
  rw [ones,decide_eq_true_eq]
  simp only [block]
  constructor
  · intro h
    exact ⟨fun j => h _ (Nat.lt_succ_of_lt j.isLt),h w.low (Nat.lt_succ_self _)⟩
  · rintro ⟨h,h'⟩ j hj
    change j.val < w.t+1 at hj
    by_cases hl : j.val < w.t
    · exact h ⟨j.val,hl⟩
    · have e : j = w.low := Fin.ext (by change j.val = w.t; omega)
      rw [e,h']

theorem block_eq (w : Window n) (x : State n) :
    (if ones (w.block.tests x) then w.block.put x (Guard.act carryFrame (w.block.get x)) else x)
      = flip w.mid x := by
  unfold flip
  rw [block_guard]
  cases h : ones (w.block.tests x) with
  | false =>
    funext j
    by_cases e : j = w.mid
    · subst j; rw [ite_eq_left (Eq.refl w.mid)]; rfl
    · exact (ite_eq_right e).symm
  | true =>
    rw [ite_eq_left (Eq.refl true)]
    change w.block.put x (Guard.act carryFrame ((x w.mid,x w.upper),x w.low)) = _
    rw [carryFrame_eq]
    funext j
    simp only [block,Bool.true_and]
    by_cases e : j = w.mid
    · rw [ite_eq_left e,ite_eq_left e]
    rw [ite_eq_right e,ite_eq_right e]
    split
    next he => rw [he]
    split
    next he => rw [he]
    · rfl

theorem compile (w : Window n) :
    ∃ p : Guard.Word Three, p.length ≤ 4*(w.t+1)^2 ∧
      ∀ x, w.block.run p x = flip w.mid x := by
  obtain ⟨p,hp,he⟩ := w.block.compile carryFrame
  exact ⟨p,hp,fun x => (he x).trans (w.block_eq x)⟩

end Window

theorem compile_lower (i : Fin n) (hi : 0 < i.val) (hu : i.val+1 < n) :
    ∃ w : Window n, w.mid = i ∧
      ∃ p : Guard.Word Three, p.length ≤ 4*i.val^2 ∧
        ∀ x, w.block.run p x = flip i x := by
  let w : Window n := ⟨i.val-1,⟨i.val+1,hu⟩,by dsimp; omega⟩
  have e : w.mid = i := Fin.ext (by dsimp [Window.mid,w]; omega)
  obtain ⟨p,hp,he⟩ := w.compile
  rw [show w.t+1 = i.val by dsimp [w]; omega] at hp
  rw [e] at he
  exact ⟨w,e,p,hp,he⟩

theorem zero_NOT (x : State (n+1)) (j : Fin (n+1)) :
    flip 0 x j = if j = 0 then !x 0 else x j := by
  have h : below 0 x = true := (below_iff _ _).mpr (by
    intro t ht; exact False.elim (Nat.not_lt_zero _ ht))
  rw [flip,h]; rfl

/-! Concatenate the actual guarded leaves. The instruction still names
a position and may test one other cell; realizing that access in a fixed
bounded alphabet is separate from this lemma. -/

inductive Leaf (k m : Nat) where
  | four (i : Fin m) (l : Guard.Letter Four)
  | three (w : Window (size k m)) (l : Guard.Letter Three)
  | lowNOT

def Leaf.act : Leaf k m → State (size k m) → State (size k m)
  | .four i l, x => pack ((patchBlock k i).run [l] (unpack x))
  | .three w l, x => w.block.run [l] x
  | .lowNOT, x => fun j => if j = 0 then !x 0 else x j

def play : List (Leaf k m) → State (size k m) → State (size k m)
  | [], x => x
  | l::ls, x => play ls (l.act x)

theorem play_append (u v : List (Leaf k m)) (x : State (size k m)) :
    play (u++v) x = play v (play u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons l u ih => rw [List.cons_append,play,play,ih]

theorem play_four (i : Fin m) (w : Guard.Word Four) (d : Data k m) :
    play (w.map (Leaf.four (k:=k) i)) (pack d) = pack ((patchBlock k i).run w d) := by
  induction w generalizing d with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨j,v⟩
    rw [List.map_cons,play,Leaf.act,unpack_pack,ih]
    rfl

theorem play_three (w : Window (size k m)) (p : Guard.Word Three) (x : State (size k m)) :
    play (p.map (Leaf.three (k:=k) (m:=m) w)) x = w.block.run p x := by
  induction p generalizing x with
  | nil => rfl
  | cons l p ih =>
    rcases l with ⟨j,v⟩
    rw [List.map_cons,play,Leaf.act,ih]
    rfl

def perGate (k m : Nat) := 4*(size k m)^2

theorem compile_patches (k : Nat) (t : Nat) (ht : t ≤ m) :
    ∃ w : List (Leaf k m), w.length ≤ t * perGate k m ∧
      ∀ d, play w (pack d) = pack (patches t ht d) := by
  induction t with
  | zero => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | succ t ih =>
    let i : Fin m := ⟨t,ht⟩
    obtain ⟨u,hu,eu⟩ := ih (Nat.le_of_lt ht)
    obtain ⟨v,hv,ev⟩ := compile_patch k i
    refine ⟨u ++ v.map (Leaf.four i),?_,?_⟩
    · rw [List.length_append,List.length_map,Nat.succ_mul]
      have he : k+m+1 ≤ size k m := by unfold size rest; omega
      exact Nat.add_le_add hu (Nat.le_trans hv (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left he 2)))
    · intro d
      rw [play_append,eu,play_four,ev]
      rfl

theorem compile_one (i : Fin (size k m)) (hu : i.val+1 < size k m) :
    ∃ w : List (Leaf k m), w.length ≤ perGate k m ∧ ∀ x, play w x = flip i x := by
  by_cases h : 0 < i.val
  · obtain ⟨w,_,p,hp,he⟩ := compile_lower i h hu
    refine ⟨p.map (Leaf.three w),?_,?_⟩
    · rw [List.length_map]
      exact Nat.le_trans hp (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_of_lt i.isLt) 2))
    · intro x
      rw [play_three,he]
  · have z : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    refine ⟨[Leaf.lowNOT],?_,?_⟩
    · have ht := Nat.one_le_pow 2 (size k m) (Nat.succ_pos _)
      change 1 ≤ 4*(size k m)^2
      omega
    · intro x
      rw [z]
      funext j
      exact (zero_NOT x j).symm

theorem compile_descend (k m t : Nat) (ht : t ≤ rest k m) :
    ∃ w : List (Leaf k m), w.length ≤ t * perGate k m ∧
      ∀ x, play w x = descend t (Nat.le_succ_of_le ht) x := by
  induction t with
  | zero => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | succ t ih =>
    let i : Fin (size k m) := ⟨t,Nat.le_succ_of_le ht⟩
    obtain ⟨u,hu,eu⟩ := compile_one (k:=k) (m:=m) i (Nat.lt_succ_of_le ht)
    obtain ⟨v,hv,ev⟩ := ih (Nat.le_of_lt ht)
    refine ⟨u ++ v,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul,Nat.add_comm u.length]
      exact Nat.add_le_add hv hu
    · intro x
      rw [play_append,eu,ev]
      rfl

def carryBudget (k m : Nat) := (m + rest k m) * perGate k m

theorem compile_complete (k m : Nat) :
    ∃ w : List (Leaf k m), w.length ≤ carryBudget k m ∧
      ∀ x, play w x = complete k m x := by
  obtain ⟨u,hu,eu⟩ := compile_patches k m (Nat.le_refl _)
  obtain ⟨v,hv,ev⟩ := compile_descend k m (rest k m) (Nat.le_refl _)
  refine ⟨u ++ v,?_,?_⟩
  · rw [List.length_append,carryBudget,Nat.add_mul]
    exact Nat.add_le_add hu hv
  · intro x
    have e := eu (unpack (k:=k) (m:=m) x)
    rw [pack_unpack] at e
    rw [play_append,e,ev]
    rfl

/-! Ordinary binary addresses, chronological order and identity padding.
Only the three ring macros are left intact. -/

abbrev Ops (n : Nat) := List (State n → State n)

def runOps : Ops n → State n → State n
  | [], x => x
  | f::w, x => runOps w (f x)

theorem runOps_append (u v : Ops n) (x : State n) :
    runOps (u++v) x = runOps v (runOps u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons f u ih => rw [List.cons_append,runOps,runOps,ih]

theorem runOps_leaf (w : List (Leaf k m)) (x : State (size k m)) :
    runOps (w.map Leaf.act) x = play w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih => rw [List.map_cons,runOps,play,ih]

def indexed (s : Nat) (w : Ops n) : Program s n := fun i => w[i.val]?.getD id

theorem eval_indexed (s : Nat) (w : Ops n) (h : w.length ≤ 2^s) (x : State n) :
    eval (indexed s w) x = runOps w x := by
  have init_eq (j : Nat) (hj : j ≤ 2^s) :
      initial (Nat.two_pow_pos s) (indexed s w) j x = runOps (w.take j) x := by
    induction j with
    | zero => rw [List.take_zero]; rfl
    | succ j ih =>
      rw [initial,ih (Nat.le_of_lt hj),List.take_add_one,runOps_append]
      simp only [indexed,address,Nat.mod_eq_of_lt hj]
      cases w[j]? <;> rfl
  unfold eval product
  rw [init_eq _ (Nat.le_refl _),List.take_of_length_le h]

def schedule (a : Assign k m) (w : List (Leaf k m)) : Ops (size k m) :=
  wires a Ring.R :: wires a Ring.after :: (w.map Leaf.act ++ [enc a])

theorem schedule_length (a : Assign k m) (w : List (Leaf k m)) :
    (schedule a w).length = w.length + 3 := by
  simp only [schedule,List.length_cons,List.length_append,List.length_map,List.length_nil]

theorem first_ring (a : Assign k m) (w : List (Leaf k m)) (s : Nat) :
    indexed s (schedule a w) (address (Nat.two_pow_pos s) 0) = wires a Ring.R := by
  simp only [indexed,address,Nat.zero_mod,schedule,List.getElem?_cons_zero,Option.getD_some]

theorem scheduled_base (a : Assign k m) (h : ∃ q : Nat, m = q+q)
    (s : Nat) (hs : carryBudget k m + 3 ≤ 2^s) :
    ∃ w : List (Leaf k m), w.length ≤ carryBudget k m ∧
      let P := indexed s (schedule a w)
      P (address (Nat.two_pow_pos s) 0) = wires a Ring.R ∧
      (∀ x, eval P x = enc a (increment _ (dec a x))) ∧ Tower P := by
  obtain ⟨w,hw,he⟩ := compile_complete k m
  have fit : (schedule a w).length ≤ 2^s := by rw [schedule_length]; omega
  have correct (x) : eval (indexed s (schedule a w)) x = enc a (increment _ (dec a x)) := by
    rw [eval_indexed s _ fit,schedule,runOps,runOps,runOps_append,runOps_leaf,he]
    exact rotated a h x
  exact ⟨w,hw,first_ring a w s,correct,
         Tower.base _ (enc a) (dec a) (dec_enc a) (enc_dec a) correct⟩

/-! Specialization to all dimensions.  Here k = 64+r with ports first
and the independent V bits next.  These are estimates for positioned
guard leaves, NOT for the eventual routed word or its succinct selector. -/

def group (j : Nat) := if j < 64 then j else 64 + (j-64)/16
def edge (j : Nat) := 3*(group j / 2) + 1 + group j % 2

theorem edge_bound (p r : Nat) (hr : r < 10*3^p)
    (hc : 10*3^p < 16*(2*3^p/3-64)) (j : Fin (64+r)) :
    edge j.val < 3^p-1+1 := by
  have h₁ : group j.val < 2*3^p/3 := by
    have h₂ : 64 < 2*3^p/3 := by omega
    have hu : (j.val-64)/16 < 2*3^p/3-64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 16)]
      omega
    unfold group
    split <;> omega
  have h₃ : 2*edge j.val ≤ 3*group j.val+2 := by
    have := Nat.div_add_mod (group j.val) 2
    unfold edge
    omega
  omega

def baseAssign (p r : Nat) (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :
    Assign (64+r) (3^p-1) :=
  fun j => ⟨edge j.val,edge_bound p r hr hc j⟩

theorem port_edge (p r : Nat) (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (i : Fin 64) :
    (baseAssign p r hr hc (i.castAdd r)).val = 3*(i.val/2)+1+i.val%2 := by
  change edge i.val = _
  simp only [edge,group,i.isLt,ite_true]

theorem tape_edge (p r : Nat) (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (j : Fin r) :
    let u := 64 + j.val/16
    (baseAssign p r hr hc (j.natAdd 64)).val = 3*(u/2)+1+u%2 := by
  change edge (64+j.val) = _
  have hg : group (64+j.val) = 64+j.val/16 := by
    unfold group
    rw [ite_eq_right (by omega)]
    omega
  rw [edge,hg]

theorem carry_budget_bound (p r : Nat) (hr : r < 10*3^p)
    (hc : 10*3^p < 16*(2*3^p/3-64)) :
    carryBudget (64+r) (3^p-1) + 3 ≤ 2^(14+6*p) := by
  let u := 3^p
  have hu : 0 < u := Nat.pow_pos (by decide)
  have hn : size (64+r) (3^p-1) ≤ 13*u := by
    unfold size rest; omega
  have hm : 3^p-1 + rest (64+r) (3^p-1) ≤ 14*u := by
    unfold rest; omega
  have hb : carryBudget (64+r) (3^p-1) ≤ (14*u)*(4*(13*u)^2) :=
    Nat.mul_le_mul hm (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
  have he : (14*u)*(4*(13*u)^2) = 9464*u^3 := by
    rw [Nat.mul_pow, show u^3 = u^2 * u by rw [Nat.pow_succ],
      show 9464 = (14:Nat)*(4*13^2) by decide]
    ac_rfl
  have hv : 0 < u^3 := Nat.pow_pos hu
  have h₁ : carryBudget (64+r) (3^p-1) + 3 ≤ 2^14*u^3 := by
    rw [he] at hb
    rw [show 2^14 = (16384:Nat) by decide]
    omega
  have h₂ : u^3 ≤ 2^(6*p) := by
    rw [show 6*p = (2*p)*3 by omega,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) p) 3
  rw [Nat.pow_add]
  exact Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)

theorem all_dimensions_base (p r s : Nat) (hr : r < 10*3^p)
    (hc : 10*3^p < 16*(2*3^p/3-64)) (hs : 16*p ≤ s) :
    size (64+r) (3^p-1) = 2*3^p+64+r ∧
    ∃ w : List (Leaf (64+r) (3^p-1)), w.length ≤ carryBudget (64+r) (3^p-1) ∧
      let a := baseAssign p r hr hc
      let P := indexed s (schedule a w)
      P (address (Nat.two_pow_pos s) 0) = wires a Ring.R ∧
      (∀ x, eval P x = enc a (increment _ (dec a x))) ∧ Tower P := by
  obtain ⟨q,hq⟩ := Ring.odd_power p
  have hp : 2 ≤ p := by
    by_cases h : 2 ≤ p
    · exact h
    have e : p = 0 ∨ p = 1 := by omega
    rcases e with h|h <;> rw [h] at hc <;> simp at hc
  have fit := Nat.le_trans (carry_budget_bound p r hr hc)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 14+6*p ≤ s by omega))
  exact ⟨by unfold size rest; omega, scheduled_base (baseAssign p r hr hc) ⟨q,by omega⟩ s fit⟩

/-! Identify what still has to be expanded for the after macro. -/

theorem after_wiring (s : Ring.State) : Ring.wiring (Ring.after s) = Ring.wiring s := by
  have ha : Ring.wiring (Ring.invA s) = Ring.wiring s := by
    rcases s with ⟨xs,⟨w,v⟩⟩
    cases w <;> rfl
  unfold Ring.after
  split
  · exact ha
  · exact (invB_wiring _).trans ha

theorem after_cut (s : Ring.State) (hc : Ring.uncut s = false) :
    Ring.after s = Ring.invR s := by
  have hi : Ring.uncut (Ring.invA s) = Ring.uncut s := by
    rcases s with ⟨xs,⟨w,_|v⟩⟩
    all_goals cases w <;> rfl
  rw [Ring.after,hc,Ring.invR,Ring.cut_N _ (hi.trans hc)]
  rfl

theorem after_open (s : Ring.State) (hc : Ring.uncut s = true) :
    Ring.after s = (s.1, Ring.pull s.2 (Ring.alternating s.1)) := by
  have he : Ring.enabled s.1 = true := by
    rw [Ring.uncut,Bool.and_eq_true] at hc
    exact hc.1
  rw [Ring.after,ite_eq_left hc,Ring.invA,Ring.recover_live _ he]

#print axioms increment_wire
#print axioms descending_increment
#print axioms lower_gate
#print axioms unpack_pack
#print axioms pack_unpack
#print axioms patch_gate
#print axioms patch_step
#print axioms telescope
#print axioms finish_guard
#print axioms all_taps
#print axioms raw_guard
#print axioms raw_project
#print axioms isolated
#print axioms ring_increment
#print axioms enc_dec
#print axioms dec_enc
#print axioms rotated
#print axioms macro_conjugacy
#print axioms power_base
#print axioms Block.run_put
#print axioms Block.compile
#print axioms compile_patch
#print axioms compile_lower
#print axioms zero_NOT
#print axioms compile_complete
#print axioms eval_indexed
#print axioms scheduled_base
#print axioms edge_bound
#print axioms port_edge
#print axioms tape_edge
#print axioms carry_budget_bound
#print axioms all_dimensions_base
#print axioms after_wiring
#print axioms after_cut
#print axioms after_open
end ReturnFocus.Carry
