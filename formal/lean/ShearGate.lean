import BeforeAfter
import CarryLeaf

/-!
Positioned NOT/CNOT/Toffoli lowering of every shear in BeforeAfter.
A first cut is implemented by a positive prefix and an inverse shear
on the prefix one edge longer. Thus no OR test or failed-mask table
is needed. Neither the tested prefix nor the mask is stored.
-/
namespace ReturnFocus.ShearGate
open BeforeAfter
open Carry (Pair Four Data size)
open CarryLeaf (Selector Layout Realizes Away)
open ClockCycle (State)
variable {n k : Nat}

/-! Eliminate the negative condition "edge c is ineffective". -/

def passes (r : Nat) (x : Vec n) :=
  decide (∀ i : Site n, i.val < r → effective x i = true)

theorem passes_iff (r : Nat) (x : Vec n) :
    passes r x = true ↔ ∀ i : Site n, i.val < r → effective x i = true := by
  simp only [passes,decide_eq_true_eq]

theorem passes_all (x : Vec n) : passes (n+1) x = test .opened x := by
  rw [Bool.eq_iff_iff,passes_iff,test,uncut_iff]
  exact ⟨fun h i => h i i.isLt,fun h i _ => h i⟩

theorem passes_next (x : Vec n) (c : Site n) :
    passes (c.val+1) x = (passes c.val x && effective x c) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,passes_iff,passes_iff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h c (Nat.lt_succ_self _)⟩
  · rintro ⟨pre,last⟩ i hi
    by_cases h : i.val < c.val
    · exact pre i h
    · have e : i = c := Fin.ext (by omega)
      rw [e,last]

theorem first_test (x : Vec n) (c : Site n) :
    test (.first c) x = ((!effective x c) && passes c.val x) := rfl

def rev (g : Shear n) : Shear n := {g with sign := !g.sign}

theorem neg_pair (a : Ring.Cell) (u : Ring.T) (b : Bool) :
    Ring.pull (Ring.pull a (signed b u)) (signed (!b) u) = a := by
  rcases a with ⟨w,_|v⟩
  · cases w <;> rfl
  · cases w
    · rfl
    · cases v <;> cases u <;> cases b <;> rfl

theorem reverse_act (g : Shear n) (x : Vec n) : (rev g).act (g.act x) = x := by
  funext i
  by_cases e : i = g.dst
  · subst i
    change (rev g).act (g.act x) (rev g).dst = _
    rw [Shear.at_dst]
    change Ring.pull (g.act x g.dst) (signed (!g.sign) (Ring.val (g.act x g.src))) = _
    rw [Shear.at_dst,Shear.off_dst _ _ _ g.ne.symm,neg_pair]
  · rw [Shear.off_dst (rev g) _ _ e,Shear.off_dst g _ _ e]

def positive (r : Nat) (g : Shear n) (x : Vec n) :=
  if passes r x then g.act x else x

theorem positive_same (r : Nat) (g : Shear n) (x : Vec n) : Same (positive r g x) x := by
  unfold positive; split
  · exact g.mark_act x
  · exact fun _ => rfl

theorem passes_same (r : Nat) {x y : Vec n} (h : Same x y) : passes r x = passes r y := by
  have he : effective x = effective y := funext (same_effective h)
  rw [Bool.eq_iff_iff,passes_iff,passes_iff,he]

theorem first_difference (c : Site n) (g : Shear n) (x : Vec n) :
    positive (c.val+1) (rev g) (positive c.val g x) = act (.first c) g x := by
  rw [positive,passes_same _ (positive_same _ _ _),passes_next,positive,act,first_test]
  cases passes c.val x <;> cases effective x c <;> first | rfl | exact reverse_act g x

/-! Physical two-cell view. -/

def atSite (g : Shear n) (d : Data k n) (v : Four) (i : Site n) :=
  if i = g.dst then v.1 else if i = g.src then v.2 else symbol d i

def put (g : Shear n) (d : Data k n) (v : Four) : Data k n :=
  let f := atSite g d v
  ⟨d.aux,fun i => f i.castSucc,(f (Fin.last n)).2,(f (Fin.last n)).1⟩

def get (g : Shear n) (d : Data k n) : Four := (symbol d g.dst,symbol d g.src)

theorem symbol_put (g : Shear n) (d : Data k n) (v : Four) (i : Site n) :
    symbol (put g d v) i = atSite g d v i := by
  cases i using Fin.lastCases <;>
    simp only [symbol,put,Fin.lastCases_last,Fin.lastCases_castSucc]

theorem data_ext {d e : Data k n} (a : d.aux = e.aux)
    (b : ∀ i, symbol d i = symbol e i) : d = e := by
  have hl := b (Fin.last n)
  simp only [symbol,Fin.lastCases_last,Prod.mk.injEq] at hl
  have hr : d.rows = e.rows := by
    funext i; simpa only [symbol,Fin.lastCases_castSucc] using b i.castSucc
  exact (show d = ⟨e.aux,e.rows,e.mate,e.top⟩ by rw [← a,← hr,← hl.1,← hl.2])

theorem get_put (g : Shear n) (d : Data k n) (v : Four) : get g (put g d v) = v := by
  simp only [get,symbol_put,atSite,g.ne.symm,ite_true,ite_false]

theorem put_get (g : Shear n) (d : Data k n) : put g d (get g d) = d := by
  refine data_ext ?_ ?_
  · rfl
  intro i
  rw [symbol_put,atSite,get]
  split
  next h => rw [h]
  split
  next h => rw [h]
  · rfl

theorem put_twice (g : Shear n) (d : Data k n) (v u : Four) :
    put g (put g d v) u = put g d u := by
  refine data_ext ?_ ?_
  · rfl
  intro i
  rw [symbol_put,symbol_put]
  unfold atSite
  rw [symbol_put,atSite]
  by_cases hd : i = g.dst
  · simp only [hd,ite_true]
  by_cases hs : i = g.src <;> simp only [hd,hs,ite_true,ite_false]

/-! Keep just one literal per outside wire or cell. For a dead target
or dead source the shear itself is the identity, so those two liveness
tests can be omitted entirely. -/

def auxNeed (a : Carry.Assign k n) (r : Nat) (g : Shear n) (u : Fin k) : Bool :=
  decide ((a u).val < r ∨ a u = g.dst)

def cellNeed (r : Nat) (g : Shear n) (i : Site n) : Bool :=
  decide (i ≠ g.dst ∧ i ≠ g.src ∧
    ∃ j : Site n, j.val < r ∧ (j = i ∨ next j = i))

def tests (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n) :
    State (k+(n+1)) :=
  Carry.join (fun u => if auxNeed a r g u then d.aux u else true)
    (fun i => if cellNeed r g i then Carry.nonzero (symbol d i) else true)

theorem cell_off (r : Nat) (g : Shear n) (i : Site n) :
    cellNeed r g i = true ↔ i ≠ g.dst ∧ i ≠ g.src ∧
      ∃ j : Site n, j.val < r ∧ (j = i ∨ next j = i) := by
  simp only [cellNeed,decide_eq_true_eq]

theorem tests_put (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n) (v : Four) :
    tests a r g (put g d v) = tests a r g d := by
  unfold tests
  apply congrArg (Carry.join (fun u => if auxNeed a r g u then d.aux u else true))
  funext i
  split
  next h =>
    obtain ⟨h₁,h₂,_⟩ := (cell_off _ _ _).mp h
    rw [symbol_put,atSite,ite_eq_right h₁,ite_eq_right h₂]
  · rfl

def block (a : Carry.Assign k n) (r : Nat) (g : Shear n) :
    Carry.Block (Data k n) Four (k+(n+1)) :=
  ⟨get g,put g,tests a r g,put_get g,get_put g,put_twice g,tests_put a r g⟩

theorem tests_iff (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n) :
    Carry.ones (tests a r g d) = true ↔
    (∀ u : Fin k, (a u).val < r ∨ a u = g.dst → d.aux u = true) ∧
    (∀ i, cellNeed r g i = true → Carry.nonzero (symbol d i) = true) := by
  rw [Carry.ones,decide_eq_true_eq,tests,Carry.all_join]
  simp only [auxNeed,decide_eq_true_eq]
  constructor
  · rintro ⟨hu,hi⟩
    exact ⟨fun u h => by simpa only [ite_eq_left h] using hu u,
      fun i h => by simpa only [ite_eq_left h] using hi i⟩
  · rintro ⟨hu,hi⟩
    constructor
    · intro u
      split
      next h => exact hu u h
      · rfl
    · intro i
      split
      next h => exact hi i h
      · rfl

theorem remote_ok (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n)
    (hd : Carry.nonzero (symbol d g.dst) = true)
    (hs : Carry.nonzero (symbol d g.src) = true) :
    Carry.ones (tests a r g d) =
      (passes r (load a d) && Carry.tap a d.aux g.dst) := by
  rw [Bool.eq_iff_iff,tests_iff,Bool.and_eq_true,passes_iff]
  simp only [actual_test,Bool.and_eq_true,Carry.tap,decide_eq_true_eq]
  constructor
  · rintro ⟨hu,hi⟩
    have alive (j : Site n) (hj : j.val < r) (i : Site n) (he : j = i ∨ next j = i) :
        Carry.nonzero (symbol d i) = true := by
      by_cases e : i = g.dst
      · rw [e,hd]
      by_cases e' : i = g.src
      · rw [e',hs]
      exact hi i ((cell_off _ _ _).mpr ⟨e,e',j,hj,he⟩)
    refine ⟨fun j hj => ⟨⟨?_,alive j hj j (.inl rfl)⟩,alive j hj _ (.inr rfl)⟩,
      fun u he => hu u (.inr he)⟩
    intro u he
    exact hu u (.inl (by rw [he]; exact hj))
  · rintro ⟨pre,last⟩
    constructor
    · intro u h
      rcases h with h|h
      · exact (pre (a u) h).1.1 u rfl
      · exact last u h
    · intro i h
      obtain ⟨_,_,j,hj,e⟩ := (cell_off r g i).mp h
      rcases e with rfl|rfl
      · exact (pre _ hj).1.2
      · exact (pre _ hj).2

def shear (b : Bool) (v : Four) : Four := (rowPair b true v.1 v.2,v.2)

theorem row_mask (b w : Bool) (v u : Pair) :
    rowPair b w v u = if w then rowPair b true v u else v := by
  cases w with
  | false => exact Ring.encode_decode _
  | true => rfl

theorem row_dead (b w : Bool) (v u : Pair)
    (h : Carry.nonzero v = false ∨ Carry.nonzero u = false) :
    rowPair b w v u = v := by
  rcases v with ⟨v₁,v₂⟩
  rcases u with ⟨u₁,u₂⟩
  cases v₁ <;> cases v₂ <;> cases u₁ <;> cases u₂ <;>
    simp [Carry.nonzero] at h <;> cases w <;> cases b <;> rfl

def localAction (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n) : Data k n :=
  if Carry.ones (tests a r g d) then put g d (shear g.sign (get g d)) else d

theorem symbol_action (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n) (i : Site n) :
    symbol (localAction a r g d) i =
      if Carry.ones (tests a r g d) = true ∧ i = g.dst then
        rowPair g.sign true (symbol d i) (symbol d g.src) else symbol d i := by
  rw [localAction]
  split
  next h =>
    rw [symbol_put,atSite,shear,get]
    by_cases e : i = g.dst
    · subst i; simp only [h,and_self,ite_true]
    · rw [ite_eq_right e]
      simp only [e,and_false,ite_false]
      split
      next he => rw [he]
      · rfl
  next h => rw [ite_eq_right (fun he => h he.1)]

theorem write_symbol (a : Carry.Assign k n) (d : Data k n) (x : Vec n)
    (h : Same x (load a d)) (i : Site n) :
    symbol (write d x) i = Ring.encode (x i).sym := by
  rw [← symbol_encode a (write d x) i,load_write _ _ _ h]

theorem local_ok (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n) :
    localAction a r g d = write d (positive r g (load a d)) := by
  refine data_ext ?_ ?_
  · unfold localAction; split <;> rfl
  intro i
  rw [symbol_action,write_symbol a _ _ (positive_same _ _ _) i]
  by_cases h : i = g.dst
  · subst i
    have tgt : Ring.encode (g.act (load a d) g.dst).sym =
        rowPair g.sign (Carry.tap a d.aux g.dst) (symbol d g.dst) (symbol d g.src) := by
      rw [Shear.at_dst]
      rfl
    cases hd : Carry.nonzero (symbol d g.dst) with
    | false =>
      have fixed (w : Bool) := row_dead g.sign w _ (symbol d g.src) (.inl hd)
      simp only [positive]
      split <;> split <;> simp only [tgt,fixed,symbol_encode]
    | true =>
      cases hs : Carry.nonzero (symbol d g.src) with
      | false =>
        have fixed (w : Bool) := row_dead g.sign w (symbol d g.dst) _ (.inr hs)
        simp only [positive]
        split <;> split <;> simp only [tgt,fixed,symbol_encode]
      | true =>
        rw [remote_ok _ _ _ _ hd hs,positive]
        cases passes r (load a d) with
        | false => exact (symbol_encode _ _ _).symm
        | true =>
          rw [ite_eq_left (Eq.refl true),tgt,row_mask g.sign (Carry.tap a d.aux g.dst)]
          simp only [Bool.true_and,and_true]
  · rw [ite_eq_right (fun he => h he.2),positive]
    split
    · rw [Shear.off_dst _ _ _ h,symbol_encode]
    · rw [symbol_encode]

/-! Algebra on the four local bits. For each of the two nonzero
source trits, choose a 3-cycle or its square. A 3-cycle is two of
Guard's double transpositions. -/

def frame (s : Bool) : Guard.Frame Four where
  pt
    | .a => ((true,false),(s,true))
    | .b => ((false,true),(s,true))
    | .e => ((true,true),(s,true))
    | .c => ((true,false),(false,false))
    | .d => ((false,true),(false,false))
    | .f => ((true,true),(false,false))
  tag
    | ((true,false),(x,true)) => if x = s then some .a else none
    | ((false,true),(x,true)) => if x = s then some .b else none
    | ((true,true),(x,true)) => if x = s then some .e else none
    | ((true,false),(false,false)) => some .c
    | ((false,true),(false,false)) => some .d
    | ((true,true),(false,false)) => some .f
    | _ => none
  decode := by intro i; cases s <;> cases i <;> rfl
  encode := by
    rintro ⟨⟨x,y⟩,u,v⟩ i h
    cases s <;> cases x <;> cases y <;> cases u <;> cases v <;> cases h <;> rfl

def tri (s : Bool) := [Guard.turn (frame s) Guard.tri, frame s]

def frames (b : Bool) := tri false ++ tri b ++ tri true

theorem frame_length (b : Bool) : (frames b).length = 6 := rfl

theorem product_append (u v : List (Guard.Frame Four)) (x : Four) :
    Guard.product (u++v) x = Guard.product v (Guard.product u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih =>
    rw [List.cons_append,Guard.product,Guard.product,ih]

theorem frame_ok (b : Bool) (x : Four) : Guard.product (frames b) x = shear b x := by
  rw [frames,product_append,product_append]
  simp only [tri,Guard.two_doubles]
  rcases x with ⟨⟨u,v⟩,s,h⟩
  cases b <;> cases u <;> cases v <;> cases s <;> cases h <;> rfl

theorem guarded (a : Carry.Assign k n) (r : Nat) (g : Shear n) :
    ∃ w : Guard.Word Four, w.length ≤ 6 * (4*(k+(n+1))^2) ∧
      ∀ d, (block a r g).run w d = localAction a r g d := by
  let b := block a r g
  obtain ⟨w,hw,he⟩ := Guard.guarded_product (X:=Data k n) (frames g.sign) (k+(n+1))
    (by omega)
  rw [frame_length] at hw
  have rp : Guard.padded (k+(n+1)) b.readAt = b.readAt := by
    funext j d
    unfold Guard.padded
    split
    · rfl
    next h => rw [Carry.Block.readAt,dite_eq_right h]
  refine ⟨w,hw,?_⟩
  intro d
  have eq : Carry.ones (tests a r g d) = true ↔
      ∀ j : Nat, j < k+(n+1) → b.readAt j d = true := by
    rw [Carry.ones,decide_eq_true_eq]
    constructor
    · intro h j hj
      rw [Carry.Block.readAt,dite_eq_left hj]
      exact h _
    · intro h i
      have h' := h i.val i.isLt
      rw [Carry.Block.readAt,dite_eq_left i.isLt] at h'
      exact h'
  have e := he b.readAt d (b.get d)
  rw [rp,frame_ok] at e
  change b.run w d = _
  rw [Carry.Block.run_eq,localAction]
  split
  next h =>
    rw [e.1 (eq.mp h)]
    rfl
  next h =>
    rw [e.2 (fun t => h (eq.mpr t))]
    exact b.keep d

/-! Name the actual four wires. Either operand, not just the target,
may be the distinguished final cell. -/
open CarryLeaf.Quad (aux aux_get)

def low (k : Nat) (i : Site n) : Fin (size k n) :=
  Fin.lastCases (motive := fun _ => Fin (size k n))
    (CarryLeaf.Quad.top k n) (CarryLeaf.Quad.lo k) i

def high (k : Nat) (i : Site n) : Fin (size k n) :=
  Fin.lastCases (motive := fun _ => Fin (size k n))
    (CarryLeaf.Quad.mate k n) (CarryLeaf.Quad.hi k) i

theorem low_get (d : Data k n) (i : Site n) :
    Carry.pack d (low k i) = (symbol d i).1 := by
  cases i using Fin.lastCases <;>
    simp only [low,symbol,Fin.lastCases_castSucc,Fin.lastCases_last,
      CarryLeaf.Quad.lo_get,CarryLeaf.Quad.top_get]

theorem high_get (d : Data k n) (i : Site n) :
    Carry.pack d (high k i) = (symbol d i).2 := by
  cases i using Fin.lastCases <;>
    simp only [high,symbol,Fin.lastCases_castSucc,Fin.lastCases_last,
      CarryLeaf.Quad.hi_get,CarryLeaf.Quad.mate_get]

theorem positions (j : Fin (size k n)) :
    (∃ u : Fin k, j = aux n u) ∨ (∃ i : Site n, j = low k i) ∨ (∃ i : Site n, j = high k i) := by
  cases j using Fin.lastCases with
  | last => exact .inr (.inl ⟨Fin.last n,by rw [low,Fin.lastCases_last]; rfl⟩)
  | cast j =>
    cases j using Fin.lastCases with
    | last => exact .inr (.inr ⟨Fin.last n,by rw [high,Fin.lastCases_last]; rfl⟩)
    | cast j =>
      cases j using Fin.addCases (m:=k) (n:=n+n) with
      | left u => exact .inl ⟨u,rfl⟩
      | right j =>
        cases j using Fin.addCases (m:=n) (n:=n) with
        | left i => exact .inr (.inl ⟨i.castSucc,by rw [low,Fin.lastCases_castSucc]; rfl⟩)
        | right i => exact .inr (.inr ⟨i.castSucc,by rw [high,Fin.lastCases_castSucc]; rfl⟩)

theorem low_inj (k : Nat) : Function.Injective (@low n k) := by
  intro i j h
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [low,Fin.lastCases_castSucc,Fin.lastCases_last,CarryLeaf.Quad.lo,
      CarryLeaf.Quad.top,Fin.ext_iff,Fin.val_castSucc,Fin.val_natAdd,Fin.val_castAdd,
      Fin.val_last,Carry.rest] at h ⊢ <;> omega

theorem high_inj (k : Nat) : Function.Injective (@high n k) := by
  intro i j h
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [high,Fin.lastCases_castSucc,Fin.lastCases_last,CarryLeaf.Quad.hi,
      CarryLeaf.Quad.mate,Fin.ext_iff,Fin.val_castSucc,Fin.val_natAdd,Fin.val_last] at h ⊢ <;> omega

theorem distinct (k : Nat) (i j : Site n) : low k i ≠ high k j := by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [low,high,Fin.lastCases_castSucc,Fin.lastCases_last,CarryLeaf.Quad.hi,
      CarryLeaf.Quad.lo,CarryLeaf.Quad.top,CarryLeaf.Quad.mate,Ne,Fin.ext_iff,Fin.val_castSucc,
      Fin.val_natAdd,Fin.val_castAdd,Fin.val_last,Carry.rest] <;> omega

theorem aux_diff (u : Fin k) (i : Site n) : low k i ≠ aux n u ∧ high k i ≠ aux n u := by
  cases i using Fin.lastCases <;>
    simp only [low,high,aux,Fin.lastCases_castSucc,Fin.lastCases_last,CarryLeaf.Quad.hi,
      CarryLeaf.Quad.lo,CarryLeaf.Quad.top,CarryLeaf.Quad.mate,Ne,Fin.ext_iff,Fin.val_castSucc,
      Fin.val_natAdd,Fin.val_castAdd,Fin.val_last,Carry.rest] <;> omega

def pos (k : Nat) (g : Shear n) (i : Fin 4) : Fin (size k n) :=
  if i.val = 0 then low k g.dst else if i.val = 1 then high k g.dst else
  if i.val = 2 then low k g.src else high k g.src

theorem pos_inj (k : Nat) (g : Shear n) : Function.Injective (pos k g) := by
  intro i j e
  have lh (a b : Site n) := distinct k a b
  have hl (a b : Site n) := (lh a b).symm
  have ll := (low_inj k).ne g.ne
  have hh := (high_inj k).ne g.ne
  unfold pos at e
  split at e <;> repeat' first | split at e
  all_goals first | exact False.elim (lh _ _ e) | exact False.elim (hl _ _ e)
                  | exact False.elim (ll e) | exact False.elim (ll e.symm)
                  | exact False.elim (hh e) | exact False.elim (hh e.symm)
                  | apply Fin.ext; omega

theorem off_aux (u : Fin k) (g : Shear n) : Away (pos k g) (aux n u) := by
  intro i
  rcases CarryLeaf.four_cases i with rfl|rfl|rfl|rfl
  · exact (aux_diff u g.dst).1
  · exact (aux_diff u g.dst).2
  · exact (aux_diff u g.src).1
  · exact (aux_diff u g.src).2

theorem off_other (k : Nat) (g : Shear n) (i : Site n) (h : i ≠ g.dst) (h' : i ≠ g.src) :
    Away (pos k g) (low k i) ∧ Away (pos k g) (high k i) := by
  constructor
  · intro j
    rcases CarryLeaf.four_cases j with rfl|rfl|rfl|rfl
    · exact (low_inj k).ne h.symm
    · exact (distinct k i g.dst).symm
    · exact (low_inj k).ne h'.symm
    · exact (distinct k i g.src).symm
  · intro j
    rcases CarryLeaf.four_cases j with rfl|rfl|rfl|rfl
    · exact distinct k g.dst i
    · exact (high_inj k).ne h.symm
    · exact distinct k g.src i
    · exact (high_inj k).ne h'.symm

def layout (a : Carry.Assign k n) (r : Nat) (g : Shear n) :
    Layout (block a r g) Carry.pack Leaf.four where
  target := pos k g
  inj := pos_inj k g
  get := by
    intro d
    funext i
    rcases CarryLeaf.four_cases i with rfl|rfl|rfl|rfl
    · exact low_get d g.dst
    · exact high_get d g.dst
    · exact low_get d g.src
    · exact high_get d g.src
  fixed := by
    intro d v j h
    change Carry.pack (put g d v) j = Carry.pack d j
    rcases positions j with ⟨u,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [aux_get,aux_get]; rfl
    · have h₁ : i ≠ g.dst := fun e => h 0 (by subst i; rfl)
      have h₂ : i ≠ g.src := fun e => h 2 (by subst i; rfl)
      rw [low_get,low_get,symbol_put,atSite,ite_eq_right h₁,ite_eq_right h₂]
    · have h₁ : i ≠ g.dst := fun e => h 1 (by subst i; rfl)
      have h₂ : i ≠ g.src := fun e => h 3 (by subst i; rfl)
      rw [high_get,high_get,symbol_put,atSite,ite_eq_right h₁,ite_eq_right h₂]

/-! Literal placement and actual physical gates. -/

theorem selector_fin (a : Carry.Assign k n) (r : Nat) (g : Shear n) (hn : 7 ≤ size k n)
    (j : Fin (k+(n+1))) :
    ∃ c : Selector (pos k g), ∀ d : Data k n,
      c.f (c.pair (Carry.pack d)) = tests a r g d j := by
  cases j using Fin.addCases with
  | left u =>
    obtain ⟨c,hc⟩ := Selector.unary (pos k g) (by omega) (aux n u) (off_aux u g)
      (fun x => if auxNeed a r g u then x else true)
    refine ⟨c,fun d => (hc _).trans ?_⟩
    simp only [aux_get,tests,Carry.join,Fin.addCases_left]
  | right i =>
    cases h : cellNeed r g i with
    | false =>
      obtain ⟨c,hc⟩ := Selector.pad (pos k g) (by omega)
      refine ⟨c,fun d => (hc _).trans ?_⟩
      simp only [tests,Carry.join,Fin.addCases_right,h,Bool.false_eq_true,ite_false]
    | true =>
      obtain ⟨hd,hs,_⟩ := (cell_off _ _ _).mp h
      obtain ⟨hl,hh⟩ := off_other k g i hd hs
      refine ⟨⟨low k i,high k i,hl,hh,distinct k i i,Carry.nonzero⟩,fun d => ?_⟩
      simp only [Selector.pair,low_get,high_get,tests,Carry.join,Fin.addCases_right,h,ite_true]

theorem selector (a : Carry.Assign k n) (r : Nat) (g : Shear n) (hn : 7 ≤ size k n)
    (j : Nat) :
    ∃ c : Selector (layout a r g).target, ∀ d : Data k n,
      c.f (c.pair (Carry.pack d)) = (block a r g).readAt j d := by
  by_cases h : j < k+(n+1)
  · obtain ⟨c,hc⟩ := selector_fin a r g hn ⟨j,h⟩
    refine ⟨c,fun d => (hc d).trans ?_⟩
    rw [Carry.Block.readAt,dite_eq_left h]
    rfl
  · obtain ⟨c,hc⟩ := Selector.pad (pos k g) (by omega)
    refine ⟨c,fun d => (hc _).trans ?_⟩
    rw [Carry.Block.readAt,dite_eq_right h]

theorem place_letter (a : Carry.Assign k n) (r : Nat) (g : Shear n) (hn : 7 ≤ size k n)
    (l : Guard.Letter Four) :
    Realizes Carry.pack ((block a r g).run [l]) 2496 := by
  rcases l with ⟨j,v⟩
  obtain ⟨c,hc⟩ := selector a r g hn j
  exact (layout a r g).place hn j v c hc (Leaf.correction_leaf v c.f)

theorem compose {X : Type} {b : Nat} {code : X → State b} {f g : X → X} {c d : Nat}
    (hf : Realizes code f c) (hg : Realizes code g d) :
    Realizes code (fun x => g (f x)) (c+d) := by
  obtain ⟨u,hu,vu,eu⟩ := hf
  obtain ⟨v,hv,vv,ev⟩ := hg
  refine ⟨u++v,?_,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add hu hv
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact vu i h
    · exact vv i h
  · intro x
    rw [Borrow.run_append,eu,ev]

theorem place_word (a : Carry.Assign k n) (r : Nat) (g : Shear n) (hn : 7 ≤ size k n)
    (w : Guard.Word Four) :
    Realizes Carry.pack ((block a r g).run w) (2496*w.length) := by
  induction w with
  | nil => exact ⟨[],Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h),fun _ => rfl⟩
  | cons l w ih =>
    rcases l with ⟨j,v⟩
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2496*w.length)]
    have h := compose (place_letter a r g hn (j,v)) ih
    exact h

def halfCost (k n : Nat) := 2496 * (6 * (4*(k+(n+1))^2))
def cost (k n : Nat) := halfCost k n + halfCost k n

def step (a : Carry.Assign k n) (r : Nat) (g : Shear n) (d : Data k n) :=
  write d (positive r g (load a d))

theorem compile_positive (a : Carry.Assign k n) (r : Nat) (g : Shear n) (hn : 7 ≤ size k n) :
    Realizes Carry.pack (step a r g) (halfCost k n) := by
  obtain ⟨w,hw,he⟩ := guarded a r g
  obtain ⟨p,hp,vp,ep⟩ := place_word a r g hn w
  refine ⟨p,Nat.le_trans hp (Nat.mul_le_mul_left _ hw),vp,?_⟩
  intro d
  rw [ep,he,local_ok]
  rfl

theorem step_first (a : Carry.Assign k n) (c : Site n) (g : Shear n) (d : Data k n) :
    step a (c.val+1) (rev g) (step a c.val g d) = write d (act (.first c) g (load a d)) := by
  rw [step,step,load_write _ _ _ (positive_same _ _ _),first_difference]
  rfl

theorem step_open (a : Carry.Assign k n) (g : Shear n) (d : Data k n) :
    step a (n+1) g d = write d (act .opened g (load a d)) := by
  rw [step,positive,passes_all,act]

theorem compile_shear (a : Carry.Assign k n) (g : Shear n) (hn : 7 ≤ size k n) (u : Mode n) :
    Realizes Carry.pack (fun d => write d (act u g (load a d))) (cost k n) := by
  cases u with
  | opened =>
    obtain ⟨p,hp,vp,ep⟩ := compile_positive a (n+1) g hn
    exact ⟨p,Nat.le_trans hp (Nat.le_add_right _ _),vp,
      fun d => (ep d).trans (congrArg Carry.pack (step_open a g d))⟩
  | first c =>
    obtain ⟨p,hp,vp,ep⟩ := compose (compile_positive a c.val g hn)
      (compile_positive a (c.val+1) (rev g) hn)
    exact ⟨p,hp,vp,fun d => (ep d).trans (congrArg Carry.pack (step_first a c g d))⟩

/-- Every conditional shear in either program on b≥7 bits is an actual
word of at most 119808*(k+n+1)^2 named gates on those same b wires. -/
theorem compile_emit (a : Carry.Assign k n) (hn : 7 ≤ size k n) (i : Mode n × Shear n) :
    Realizes id (emit a i) (cost k n) := by
  rcases i with ⟨u,g⟩
  obtain ⟨p,hp,vp,ep⟩ := compile_shear a g hn u
  refine ⟨p,hp,vp,fun x => ?_⟩
  have h := ep (Carry.unpack (k:=k) (m:=n) x)
  rw [Carry.pack_unpack] at h
  exact h

theorem cost_eq (k n : Nat) : cost k n = 119808*(k+n+1)^2 := by
  unfold cost halfCost
  rw [Nat.add_assoc k n 1]
  omega

theorem compile_code (a : Carry.Assign k n) (hn : 7 ≤ size k n) (w : Code n) :
    Realizes id (physical a w) (w.length * cost k n) := by
  induction w with
  | nil => exact ⟨[],Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h),fun _ => rfl⟩
  | cons i w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have h := compose (compile_emit a hn i) ih
    exact h

theorem before (a : Carry.Assign k n) (hn : 7 ≤ size k n) :
    Realizes id (Carry.enc a) (n * cost k n) := by
  have h := compile_code a hn (beforeCode n)
  rw [(lengths n).1,show physical a (beforeCode n) = Carry.enc a from funext (before_wires a)] at h
  exact h

theorem after (a : Carry.Assign k n) (hn : 7 ≤ size k n) (ho : ∃ q, n = q+q) :
    Realizes id (Carry.wires a Ring.after) ((n+(n+1)*n) * cost k n) := by
  have h := compile_code a hn (afterCode n)
  rw [(lengths n).2,show physical a (afterCode n) = Carry.wires a Ring.after
    from funext (after_wires a ho)] at h
  exact h

#print axioms first_difference
#print axioms tests_put
#print axioms remote_ok
#print axioms local_ok
#print axioms frame_ok
#print axioms guarded
#print axioms positions
#print axioms pos_inj
#print axioms selector
#print axioms place_letter
#print axioms place_word
#print axioms compile_positive
#print axioms step_first
#print axioms compile_shear
#print axioms compile_emit
#print axioms cost_eq
#print axioms compile_code
#print axioms before
#print axioms after
end ReturnFocus.ShearGate
