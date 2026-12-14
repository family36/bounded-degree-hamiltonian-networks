import Carry
import Std

/-!
A positioned decomposition of both Ring.before and Ring.after.
The program rereads its guard on the CURRENT state at each two-cell shear.
No tap or copy of the cut index is allocated as auxiliary state.
-/
namespace ReturnFocus.BeforeAfter
open Ring
open Ring.T

abbrev Site (n : Nat) := Fin (n+1)
abbrev Vec (n : Nat) := Site n → Cell

variable {n m k : Nat}

/-! The final position is distinguished but its index is not changed
during evaluation. -/
def body (x : Vec n) := List.ofFn (fun i : Fin n => x i.castSucc)
def canon (x : Vec n) : Ring.State := (body x,x (Fin.last n))
def tail (x : Vec (n+1)) : Vec n := fun i => x i.succ

theorem body_length (x : Vec n) : (body x).length = n := List.length_ofFn

theorem body_cons (x : Vec (n+1)) : body x = x 0 :: body (tail x) := by
  simp only [body,List.ofFn_succ,Fin.castSucc_zero,tail,Fin.succ_castSucc]

theorem last_tail (x : Vec (n+1)) : tail x (Fin.last n) = x (Fin.last (n+1)) := rfl

theorem front (x : Vec n) :
    first (val (x (Fin.last n))) (body x) = val (x 0) := by
  cases n with
  | zero => rfl
  | succ n => rw [body_cons]; rfl

theorem canon_inj : Function.Injective (@canon n) := by
  intro x y h
  funext i
  cases i using Fin.lastCases with
  | last => exact congrArg Prod.snd h
  | cast j =>
    have he : body x = body y := congrArg Prod.fst h
    have ht := congrArg (fun s => s[j.val]?) he
    simpa only [body,List.getElem?_ofFn,j.isLt,dite_true,Option.some.injEq] using ht

def shift (i : Site n) (k : Nat) : Site n :=
  ⟨(i.val+k) % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem shift_add (i : Site n) (k l : Nat) : shift (shift i k) l = shift i (k+l) := by
  apply Fin.ext
  simp only [shift,Nat.mod_add_mod,Nat.add_assoc]

theorem shift_wrap (i : Site n) : shift i (n+1) = i := by
  apply Fin.ext
  simp [shift,Nat.mod_eq_of_lt i.isLt]

def next (i : Site n) := shift i 1

theorem next_last (n : Nat) : next (Fin.last n) = 0 := by
  apply Fin.ext
  simp [next,shift]

theorem next_cast (i : Fin n) : next i.castSucc = i.succ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

def sync (x : Vec n) : Vec n := fun i => push (x i) (val (x (next i)))

theorem body_sync (x : Vec n) :
    body (sync x) = sweep (val (x (Fin.last n))) (body x) := by
  have e : body (sync x) =
      List.ofFn (fun i : Fin n => push (x i.castSucc) (val (x i.succ))) := by
    simp only [body,sync,next_cast]
  rw [e]
  clear e
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,body_cons,sweep,← last_tail x,front,← ih (tail x)]
    simp only [Fin.castSucc_zero,tail,Fin.succ_castSucc]

theorem canon_sync (x : Vec n) : canon (sync x) = R (canon x) := by
  simp only [canon,R,body_sync,front]
  rw [sync, next_last]

/-! A positioned shear has two distinct cells. The target's own mask
is its only tap. The sign bit chooses subtraction versus addition. -/

def signed (b : Bool) (a : T) := if b then neg a else a

structure Shear (n : Nat) where
  dst : Site n
  src : Site n
  ne : dst ≠ src
  sign : Bool

namespace Shear

def act (g : Shear n) (x : Vec n) : Vec n := fun i =>
  if i = g.dst then pull (x i) (signed g.sign (val (x g.src))) else x i

theorem at_dst (g : Shear n) (x : Vec n) :
    g.act x g.dst = pull (x g.dst) (signed g.sign (val (x g.src))) := by
  simp only [act,ite_true]

theorem off_dst (g : Shear n) (x : Vec n) (i : Site n) (h : i ≠ g.dst) :
    g.act x i = x i := by simp only [act,h,ite_false]

theorem pull_preserves (c : Cell) (v : T) : mark (pull c v) = mark c := by
  rcases c with ⟨b,_|u⟩ <;> cases b <;> rfl

theorem mark_act (g : Shear n) (x : Vec n) (i : Site n) :
    mark (g.act x i) = mark (x i) := by
  unfold act
  split
  · exact pull_preserves _ _
  · rfl

def map (e : Site n → Site m) (he : Function.Injective e) (g : Shear n) : Shear m :=
  ⟨e g.dst,e g.src,he.ne g.ne,g.sign⟩

theorem map_act (e : Site n → Site m) (he : Function.Injective e)
    (g : Shear n) (x : Vec m) :
    (map e he g).act x ∘ e = g.act (x ∘ e) := by
  funext i
  have eq : e i = e g.dst ↔ i = g.dst := ⟨fun h => he h,congrArg e⟩
  simp only [Function.comp_apply,act,map,eq]

end Shear

abbrev Word (n : Nat) := List (Shear n)

def run : Word n → Vec n → Vec n
  | [], x => x
  | g::w, x => run w (g.act x)

theorem run_append (u v : Word n) (x : Vec n) : run (u++v) x = run v (run u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih => rw [List.cons_append,run,run,ih]

theorem run_mark (w : Word n) (x : Vec n) (i : Site n) :
    mark (run w x i) = mark (x i) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => rw [run,ih,Shear.mark_act]

theorem run_map (e : Site n → Site m) (he : Function.Injective e)
    (w : Word n) (x : Vec m) :
    run (w.map (Shear.map e he)) x ∘ e = run w (x ∘ e) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => rw [List.map_cons,run,ih,Shear.map_act]; rfl

theorem succ_inj : Function.Injective (fun i : Site n => i.succ) :=
  fun _ _ h => Fin.succ_inj.mp h

def up (w : Word n) : Word (n+1) := w.map (Shear.map Fin.succ succ_inj)

theorem up_length (w : Word n) : (up w).length = w.length := List.length_map _

theorem up_front (w : Word n) (x : Vec (n+1)) : run (up w) x 0 = x 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    change run (up w) ((Shear.map Fin.succ succ_inj g).act x) 0 = _
    rw [ih]
    exact Shear.off_dst _ _ _ (Ne.symm (Fin.succ_ne_zero _))

theorem up_tail (w : Word n) (x : Vec (n+1)) : tail (run (up w) x) = run w (tail x) :=
  run_map _ succ_inj w x

/-! Before: the decreasing adjacent sweep. -/

def headEdge (n : Nat) : Shear (n+1) :=
  ⟨0,Fin.succ 0,Ne.symm (Fin.succ_ne_zero _),false⟩

def back : (n : Nat) → Word n
  | 0 => []
  | n+1 => up (back n) ++ [headEdge n]

theorem back_length (n : Nat) : (back n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [back,List.length_append,up_length,ih]; rfl

theorem head_tail (x : Vec (n+1)) : tail ((headEdge n).act x) = tail x := by
  funext i; exact Shear.off_dst _ _ _ (Fin.succ_ne_zero i)

theorem head_last (x : Vec (n+1)) :
    (headEdge n).act x (Fin.last _) = x (Fin.last _) := congrFun (head_tail x) (Fin.last _)

theorem head_value (x : Vec (n+1)) :
    (headEdge n).act x 0 = pull (x 0) (val (tail x 0)) := Shear.at_dst _ _

theorem back_ok (x : Vec n) :
    body (run (back n) x) = unsweep (val (x (Fin.last _))) (body x) ∧
    run (back n) x (Fin.last _) = x (Fin.last _) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hb,hl⟩ := ih (tail x)
    rw [back,run_append,run,run]
    constructor
    · rw [body_cons,head_value,head_tail,up_front,up_tail,
        ← front (run (back n) (tail x)),hl,hb,body_cons,← last_tail x,unsweep]
    · rw [head_last,← last_tail (run (up (back n)) x),up_tail,hl,last_tail]

theorem canon_back (x : Vec n) : canon (run (back n) x) = invB (canon x) :=
  Prod.ext (back_ok x).1 (back_ok x).2

/-! After on an uncut word: a fixed fan of alternating shears to
the distinguished last coordinate, with increasing source index. -/

def fanEdge (n : Nat) (b : Bool) : Shear (n+1) :=
  ⟨Fin.last _,0,Fin.succ_ne_zero (Fin.last n),b⟩

def fan : (n : Nat) → Bool → Word n
  | 0, _ => []
  | n+1, b => fanEdge n b :: up (fan n (!b))

theorem fan_length (n : Nat) (b : Bool) : (fan n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [fan,List.length_cons,up_length,ih]

theorem fan_edge_body (x : Vec (n+1)) (b : Bool) :
    body ((fanEdge n b).act x) = body x := by
  unfold body
  apply congrArg List.ofFn
  funext i
  exact Shear.off_dst _ _ _ (fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val e))

theorem fan_edge_tail (x : Vec (n+1)) (b : Bool) :
    body (tail ((fanEdge n b).act x)) = body (tail x) := by
  have h := fan_edge_body x b
  rw [body_cons,body_cons,List.cons.injEq] at h
  exact h.2

theorem fan_edge_top (x : Vec (n+1)) (b : Bool) :
    (fanEdge n b).act x (Fin.last _) = pull (x (Fin.last _)) (signed b (val (x 0))) :=
  Shear.at_dst _ _

theorem fan_front (x : Vec (n+1)) (b : Bool) : (fanEdge n b).act x 0 = x 0 :=
  Shear.off_dst _ _ _ (Ne.symm (Fin.succ_ne_zero (Fin.last n)))

theorem pull_signed_pair (c : Cell) (a r : T) (b : Bool) :
    pull (pull c (signed b a)) (signed (!b) r) = pull c (signed b (sub a r)) := by
  rcases c with ⟨w,_|v⟩
  · cases w <;> rfl
  · cases w
    · rfl
    · cases v <;> cases a <;> cases r <;> cases b <;> rfl

theorem pull_zero (c : Cell) (b : Bool) : pull c (signed b z) = c := by
  rcases c with ⟨w,_|v⟩ <;> cases w <;> cases b <;> simp [signed,pull,sub,neg]

theorem fan_ok (x : Vec n) (b : Bool) :
    body (run (fan n b) x) = body x ∧
    run (fan n b) x (Fin.last _) =
      pull (x (Fin.last _)) (signed b (alternating (body x))) := by
  induction n generalizing b with
  | zero => exact ⟨rfl,(pull_zero _ b).symm⟩
  | succ n ih =>
    obtain ⟨hb,hl⟩ := ih (tail ((fanEdge n b).act x)) (!b)
    rw [fan,run]
    constructor
    · rw [body_cons,up_front,up_tail,hb,fan_edge_tail,fan_front,body_cons]
    · rw [← last_tail (run (up (fan n (!b))) ((fanEdge n b).act x)),up_tail,
        hl,last_tail,fan_edge_top,fan_edge_tail,
        pull_signed_pair,body_cons,alternating]

theorem canon_fan (x : Vec n) (h : uncut (canon x) = true) :
    canon (run (fan n false) x) = after (canon x) := by
  rw [Carry.after_open _ h]
  exact Prod.ext (fan_ok x false).1 (fan_ok x false).2

/-! A cut may occur at ANY edge. Rotate the *names* of the shears,
not the data or the taps, so that this edge becomes the omitted edge. -/

def Same (x y : Vec n) := ∀ i, mark (x i) = mark (y i)
def effective (x : Vec n) (i : Site n) := active (x i) && live (x (next i))

theorem same_effective {x y : Vec n} (h : Same x y) (i : Site n) :
    effective x i = effective y i := by
  have ht : (x i).tap = (y i).tap := congrArg Prod.fst (h i)
  have hl (j) : live (x j) = live (y j) := congrArg Prod.snd (h j)
  rw [effective,effective,active,active,ht,hl,hl]

theorem uncut_iff (x : Vec n) :
    uncut (canon x) = true ↔ ∀ i, effective x i = true := by
  have a : uncut (canon x) = true ↔ ∀ i, active (x i) = true := by
    simp only [uncut,canon,body,Bool.and_eq_true,Carry.enabled_all]
    constructor
    · rintro ⟨h,l⟩ i
      cases i using Fin.lastCases with
      | last => exact l
      | cast j => exact h j
    · intro h; exact ⟨fun i => h _,h _⟩
  rw [a]
  constructor
  · intro h i
    have l := h (next i)
    rw [active,Bool.and_eq_true] at l
    rw [effective,h,l.2]
    rfl
  · intro h i
    have e := h i
    rw [effective,Bool.and_eq_true] at e
    exact e.1

theorem inactive (x : Vec n) (i : Site n) (h : effective x i = false) :
    uncut (canon x) = false := by
  cases hu : uncut (canon x) with
  | false => rfl
  | true =>
    have t := (uncut_iff x).mp hu i
    rw [h] at t
    contradiction

theorem dead_val (c : Cell) (h : live c = false) : val c = z := by
  rcases c with ⟨w,_|v⟩
  · rfl
  · contradiction

theorem ineffective_fixed (x : Vec n) (i : Site n) (h : effective x i = false) :
    sync x i = x i := by
  apply edge_fixed
  cases ht : active (x i) with
  | false => exact Or.inl rfl
  | true =>
    rw [effective,ht,Bool.true_and] at h
    exact Or.inr (dead_val _ h)

def rot (c i : Site n) := shift i (c.val+1)
def undo (c i : Site n) := shift i (n-c.val)

theorem undo_rot (c i : Site n) : undo c (rot c i) = i := by
  unfold undo rot
  rw [shift_add,show c.val+1+(n-c.val) = n+1 by omega,shift_wrap]

theorem rot_undo (c i : Site n) : rot c (undo c i) = i := by
  unfold undo rot
  rw [shift_add,show n-c.val+(c.val+1) = n+1 by omega,shift_wrap]

theorem rot_inj (c : Site n) : Function.Injective (rot c) := by
  intro i j h
  rw [← undo_rot c i,← undo_rot c j,h]

theorem rot_last (c : Site n) : rot c (Fin.last n) = c := by
  apply Fin.ext
  simp only [rot,shift,Fin.val_last]
  rw [show n+(c.val+1) = c.val+(n+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt c.isLt]

theorem rot_next (c i : Site n) : rot c (next i) = next (rot c i) := by
  unfold rot next
  rw [shift_add,shift_add,Nat.add_comm 1]

theorem sync_rot (x : Vec n) (c : Site n) : sync (x ∘ rot c) = sync x ∘ rot c := by
  funext i
  simp only [sync,Function.comp_apply,rot_next]

def rewind (c : Site n) := (back n).map (Shear.map (rot c) (rot_inj c))

theorem rewind_length (c : Site n) : (rewind c).length = n := by
  rw [rewind,List.length_map,back_length]

theorem drop_last (x : Vec n) (h : effective x (Fin.last _) = false) :
    R (canon x) = B (canon x) := by
  rw [← canon_sync]
  exact Prod.ext (body_sync x) (ineffective_fixed x (Fin.last n) h)

theorem sync_back (x : Vec n) (h : effective x (Fin.last _) = false) :
    sync (run (back n) x) = x := by
  have he : effective (run (back n) x) (Fin.last _) = false :=
    (same_effective (run_mark (back n) x) _).trans h
  apply canon_inj
  rw [canon_sync,drop_last _ he,canon_back,R_B]

theorem sync_rewind (x : Vec n) (c : Site n) (h : effective x c = false) :
    sync (run (rewind c) x) = x := by
  have hl : effective (x ∘ rot c) (Fin.last _) = false := by
    simp only [effective,Function.comp_apply,rot_next,rot_last]
    exact h
  have hr : sync (run (rewind c) x) ∘ rot c = x ∘ rot c := by
    rw [← sync_rot,rewind,run_map,sync_back _ hl]
  funext i
  have e := congrFun hr (undo c i)
  simpa only [Function.comp_apply,rot_undo] using e

theorem rewind_after (ho : ∃ q : Nat, n = q+q) (x : Vec n) (c : Site n)
    (h : effective x c = false) :
    canon (run (rewind c) x) = after (canon x) := by
  have hodd : oddWidth (canon (run (rewind c) x)) := by
    rw [oddWidth,canon,body_length]
    exact ho
  have hl := left_inverse _ hodd
  rw [← canon_sync,sync_rewind _ _ h] at hl
  rw [Carry.after_cut _ (inactive x c h),hl]

/-! Fixed programs. Each cut block checks its own index, with no
stored selector. Earlier writes leave all the tests invariant. -/

inductive Mode (n : Nat) where
  | opened
  | first (c : Site n)

def test : Mode n → Vec n → Bool
  | .opened, x => uncut (canon x)
  | .first c, x => !effective x c &&
      decide (∀ j : Site n, j.val < c.val → effective x j = true)

theorem first_iff (x : Vec n) (c : Site n) :
    test (.first c) x = true ↔ effective x c = false ∧
      ∀ j : Site n, j.val < c.val → effective x j = true := by
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]

theorem test_same {x y : Vec n} (h : Same x y) (a : Mode n) : test a x = test a y := by
  have he : effective x = effective y := funext (same_effective h)
  rw [Bool.eq_iff_iff]
  cases a with
  | opened => rw [test,test,uncut_iff,uncut_iff,he]
  | first c => rw [first_iff,first_iff,he]

theorem first_unique (x : Vec n) (c d : Site n)
    (hc : test (.first c) x = true) (hd : test (.first d) x = true) : c = d := by
  obtain ⟨a,b⟩ := (first_iff _ _).mp hc
  obtain ⟨e,f⟩ := (first_iff _ _).mp hd
  apply Fin.ext
  rcases Nat.lt_trichotomy c.val d.val with h|h|h
  · have hh := f c h; rw [a] at hh; contradiction
  · exact h
  · have hh := b d h; rw [e] at hh; contradiction

theorem first_exists (x : Vec n) (h : uncut (canon x) = false) :
    ∃ c, test (.first c) x = true := by
  have prefixCheck (t : Nat) (ht : t ≤ n+1) :
      (∀ j : Site n, j.val < t → effective x j = true) ∨
      ∃ c, test (.first c) x = true := by
    induction t with
    | zero => exact Or.inl fun _ hj => False.elim (Nat.not_lt_zero _ hj)
    | succ t ih =>
      rcases ih (Nat.le_of_lt ht) with pre|found
      · let c : Site n := ⟨t,ht⟩
        cases he : effective x c with
        | false => exact .inr ⟨c,(first_iff x c).mpr ⟨he,pre⟩⟩
        | true =>
          left
          intro j hj
          by_cases hj' : j.val < t
          · exact pre j hj'
          · have e : j = c := Fin.ext (by dsimp [c]; omega)
            rw [e,he]
      · exact .inr found
  rcases prefixCheck _ (Nat.le_refl _) with pre|found
  · have hh := (uncut_iff x).mpr (fun j => pre j j.isLt)
    rw [h] at hh
    contradiction
  · exact found

abbrev Code (n : Nat) := List (Mode n × Shear n)
def guarded (a : Mode n) (w : Word n) : Code n := w.map (Prod.mk a)

def act (a : Mode n) (g : Shear n) (x : Vec n) :=
  if test a x then g.act x else x

def play : Code n → Vec n → Vec n
  | [], x => x
  | (a,g)::w, x => play w (act a g x)

theorem act_same (a : Mode n) (g : Shear n) (x : Vec n) : Same (act a g x) x := by
  unfold act
  split
  · exact Shear.mark_act g x
  · exact fun _ => rfl

theorem play_append (u v : Code n) (x : Vec n) : play (u++v) x = play v (play u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih =>
    rcases i with ⟨a,g⟩
    rw [List.cons_append,play,play,ih]

theorem play_same (w : Code n) (x : Vec n) : Same (play w x) x := by
  induction w generalizing x with
  | nil => exact fun _ => rfl
  | cons i w ih =>
    rcases i with ⟨a,g⟩
    exact fun j => (ih _ j).trans (act_same a g x j)

theorem play_guarded (a : Mode n) (w : Word n) (x : Vec n) :
    play (guarded a w) x = if test a x then run w x else x := by
  induction w generalizing x with
  | nil => simp [guarded,play,run]
  | cons g w ih =>
    change play (guarded a w) (act a g x) = _
    rw [ih,test_same (act_same a g x) a,act]
    cases test a x <;> rfl

def cutBlocks (l : List (Site n)) : Code n :=
  l.flatMap (fun c => guarded (.first c) (rewind c))

theorem cutBlocks_length (l : List (Site n)) : (cutBlocks l).length = l.length * n := by
  induction l with
  | nil => simp [cutBlocks]
  | cons c l ih =>
    change (guarded (.first c) (rewind c) ++ cutBlocks l).length = _
    rw [List.length_append,guarded,List.length_map,rewind_length,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem skip_cuts (l : List (Site n)) (x : Vec n)
    (h : ∀ c ∈ l, test (.first c) x ≠ true) :
    play (cutBlocks l) x = x := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change play (guarded (.first c) (rewind c) ++ cutBlocks l) x = _
    rw [play_append,play_guarded,ite_eq_right (h c List.mem_cons_self)]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem execute_cut (l : List (Site n)) (hn : l.Nodup) (x : Vec n)
    (c : Site n) (hc : c ∈ l) (ht : test (.first c) x = true) :
    play (cutBlocks l) x = run (rewind c) x := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hc)
  | cons d l ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp hn
    change play (guarded (.first d) (rewind d) ++ cutBlocks l) x = _
    rw [play_append,play_guarded]
    by_cases e : c = d
    · subst d
      rw [ite_eq_left ht]
      apply skip_cuts
      intro i hi h
      rw [test_same (run_mark (rewind c) x) (.first i)] at h
      exact notin ((first_unique x i c h ht) ▸ hi)
    · rw [ite_eq_right (fun h => e (first_unique x c d ht h))]
      exact ih nd ((List.mem_cons.mp hc).resolve_left e)

def beforeCode (n : Nat) : Code n := guarded .opened (back n)
def afterCode (n : Nat) : Code n :=
  guarded .opened (fan n false) ++ cutBlocks (List.finRange (n+1))

theorem lengths (n : Nat) :
    (beforeCode n).length = n ∧ (afterCode n).length = n + (n+1)*n := by
  simp only [beforeCode,afterCode,guarded,List.length_append,List.length_map,
    back_length,fan_length,cutBlocks_length,List.length_finRange,and_self]

theorem before_ok (x : Vec n) :
    canon (play (beforeCode n) x) = before (canon x) := by
  rw [beforeCode,play_guarded,test,before]
  cases uncut (canon x) with
  | false => rfl
  | true => exact canon_back x

theorem after_ok (ho : ∃ q : Nat, n = q+q) (x : Vec n) :
    canon (play (afterCode n) x) = after (canon x) := by
  rw [afterCode,play_append,play_guarded,test]
  cases h : uncut (canon x) with
  | false =>
    obtain ⟨c,ht⟩ := first_exists x h
    change canon (play (cutBlocks (List.finRange (n+1))) x) = _
    rw [execute_cut _ (List.nodup_finRange _) x c (List.mem_finRange _) ht]
    exact rewind_after ho x c ((first_iff _ _).mp ht).1
  | true =>
    have hr : ∀ c ∈ List.finRange (n+1), test (.first c) (run (fan n false) x) ≠ true := by
      intro c _ hc
      rw [test_same (run_mark (fan n false) x) (.first c)] at hc
      have hf := inactive x c ((first_iff _ _).mp hc).1
      rw [h] at hf
      contradiction
    rw [ite_eq_left (Eq.refl true),skip_cuts _ _ hr]
    exact canon_fan x h

/-! Recompute taps from physical ports and tape at every instruction,
and repack the result after every shear. -/

def symbol (d : Carry.Data k n) : Site n → Carry.Pair :=
  Fin.lastCases (motive := fun _ => Carry.Pair) (d.top,d.mate) d.rows

def load (a : Carry.Assign k n) (d : Carry.Data k n) : Vec n :=
  fun i => ⟨Carry.tap a d.aux i,decode (symbol d i)⟩

theorem canon_load (a : Carry.Assign k n) (d : Carry.Data k n) :
    canon (load a d) = Carry.raw a d := by
  simp only [canon,body,load,symbol,Fin.lastCases_last,Fin.lastCases_castSucc,
    Carry.raw]
  rfl

theorem actual_test (a : Carry.Assign k n) (d : Carry.Data k n) (i : Site n) :
    effective (load a d) i =
      ((Carry.tap a d.aux i && Carry.nonzero (symbol d i)) &&
        Carry.nonzero (symbol d (next i))) := by
  simp only [effective,active,load,Carry.live_pair]

theorem same_wiring {x y : Vec n} (h : Same x y) :
    wiring (canon x) = wiring (canon y) := by
  have hp (i : Site n) : (x i).tap = (y i).tap := congrArg Prod.fst (h i)
  simp only [wiring,canon,body,List.map_ofFn,Function.comp_def,hp]

def write (d : Carry.Data k n) (x : Vec n) := Carry.project (m:=n) d.aux (canon x)

theorem write_load (a : Carry.Assign k n) (d : Carry.Data k n) : write d (load a d) = d := by
  rw [write,canon_load,Carry.project_raw]

theorem load_write (a : Carry.Assign k n) (d : Carry.Data k n) (x : Vec n)
    (h : Same x (load a d)) : load a (write d x) = x := by
  have hw := same_wiring h
  rw [canon_load] at hw
  apply canon_inj
  rw [canon_load,write,Carry.raw_project a d _ hw]

def emit (a : Carry.Assign k n) (i : Mode n × Shear n) (x : ClockCycle.State (Carry.size k n)) :=
  let d := Carry.unpack (k:=k) (m:=n) x
  Carry.pack (write d (act i.1 i.2 (load a d)))

def physical (a : Carry.Assign k n) (w : Code n) := Carry.runOps (w.map (emit a))

theorem physical_eval (a : Carry.Assign k n) (w : Code n) (d : Carry.Data k n) :
    physical a w (Carry.pack d) = Carry.pack (write d (play w (load a d))) := by
  induction w generalizing d with
  | nil => rw [play,write_load]; rfl
  | cons i w ih =>
    rcases i with ⟨u,g⟩
    change physical a w (emit a (u,g) (Carry.pack d)) = _
    simp only [emit,Carry.unpack_pack]
    rw [ih,load_write _ _ _ (act_same u g _),play]
    rfl

theorem before_wires (a : Carry.Assign k n) (x : ClockCycle.State (Carry.size k n)) :
    physical a (beforeCode n) x = Carry.wires a before x := by
  have h := physical_eval a (beforeCode n) (Carry.unpack (k:=k) (m:=n) x)
  rw [Carry.pack_unpack,write,before_ok,canon_load] at h
  exact h

theorem after_wires (a : Carry.Assign k n) (ho : ∃ q : Nat, n = q+q)
    (x : ClockCycle.State (Carry.size k n)) :
    physical a (afterCode n) x = Carry.wires a after x := by
  have h := physical_eval a (afterCode n) (Carry.unpack (k:=k) (m:=n) x)
  rw [Carry.pack_unpack,write,after_ok ho,canon_load] at h
  exact h

theorem power_wires (p : Nat) (a : Carry.Assign k (3^p-1)) :
    physical a (beforeCode _) = Carry.enc a ∧
    physical a (afterCode _) = Carry.wires a after := by
  obtain ⟨q,hq⟩ := Ring.odd_power p
  exact ⟨funext (before_wires a),funext (after_wires a ⟨q,by omega⟩)⟩

/-! Positive literals for one effective edge, and a disjoint expansion
for the first failed test. The k port/tape slots not assigned to this
edge are true predicates, so the layout needs no scattered index list. -/

def atom (a : Carry.Assign k n) (d : Carry.Data k n) (i : Site n) : ClockCycle.State (k+2) :=
  Carry.join (fun j => if a j = i then d.aux j else true)
    (fun j : Fin 2 => if j.val = 0 then Carry.nonzero (symbol d i)
      else Carry.nonzero (symbol d (next i)))

theorem effective_atoms (a : Carry.Assign k n) (d : Carry.Data k n) (i : Site n) :
    effective (load a d) i = true ↔ ∀ t, atom a d i t = true := by
  rw [actual_test,atom,Carry.all_join]
  simp only [Bool.and_eq_true,Carry.tap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,hi⟩,hn⟩
    constructor
    · intro j
      split
      next he => exact h j he
      · rfl
    · intro j
      split
      · exact hi
      · exact hn
  · rintro ⟨h,hs⟩
    refine ⟨⟨?_,hs 0⟩,hs 1⟩
    intro j hj
    simpa only [hj,ite_true] using h j

def failure (x : ClockCycle.State m) (u : Fin m) :=
  x u = false ∧ ∀ t, t.val < u.val → x t = true

theorem failed_unique (x : ClockCycle.State m) (u v : Fin m)
    (hu : failure x u) (hv : failure x v) : u = v := by
  apply Fin.ext
  rcases Nat.lt_trichotomy u.val v.val with h|h|h
  · have e := hv.2 u h; rw [hu.1] at e; contradiction
  · exact h
  · have e := hu.2 v h; rw [hv.1] at e; contradiction

theorem fail_or_all (x : ClockCycle.State m) :
    (∀ t, x t = true) ∨ ∃ u, failure x u := by
  induction m with
  | zero => exact Or.inl fun t => Fin.elim0 t
  | succ m ih =>
    cases h : x 0 with
    | false =>
      exact .inr ⟨0,h,fun t ht => False.elim (Nat.not_lt_zero _ ht)⟩
    | true =>
      rcases ih (fun t => x t.succ) with ht|⟨u,hu,he⟩
      · left; rw [Fin.forall_fin_succ]; exact ⟨h,ht⟩
      · right
        refine ⟨u.succ,hu,?_⟩
        intro t
        cases t using Fin.cases with
        | zero => exact fun _ => h
        | succ t => exact fun ht => he t (Nat.lt_of_succ_lt_succ ht)

def cutCase (a : Carry.Assign k n) (d : Carry.Data k n) (c : Site n) (u : Fin (k+2)) :=
  (∀ i : Site n, i.val < c.val → ∀ t, atom a d i t = true) ∧ failure (atom a d c) u

theorem opened_atoms (a : Carry.Assign k n) (d : Carry.Data k n) :
    test .opened (load a d) = true ↔ ∀ i t, atom a d i t = true := by
  simp only [test,uncut_iff,effective_atoms]

theorem first_atoms (a : Carry.Assign k n) (d : Carry.Data k n) (c : Site n) :
    test (.first c) (load a d) = true ↔
      ∃ u, cutCase a d c u ∧ ∀ v, cutCase a d c v → v = u := by
  rw [first_iff]
  constructor
  · rintro ⟨h,pre⟩
    rcases fail_or_all (atom a d c) with all|⟨u,hu⟩
    · have ht := (effective_atoms a d c).mpr all
      rw [h] at ht
      contradiction
    · exact ⟨u,⟨fun i hi => (effective_atoms _ _ _).mp (pre i hi),hu⟩,
        fun v hv => failed_unique _ _ _ hv.2 hu⟩
  · rintro ⟨u,⟨pre,hu⟩,_⟩
    refine ⟨?_,fun j hj => (effective_atoms _ _ _).mpr (pre j hj)⟩
    cases h : effective (load a d) c with
    | false => rfl
    | true =>
      have ht := (effective_atoms a d c).mp h u
      rw [hu.1] at ht
      contradiction

/-- Pointwise input/output description for one emitted letter: the raw
port/tape bank is fixed, and after its guard and tap only the indicated
two cells supply data to the shear. -/
def rowPair (b : Bool) (w : Bool) (v u : Carry.Pair) : Carry.Pair :=
  encode (pull ⟨w,decode v⟩ (signed b ((decode u).getD z))).sym

theorem symbol_encode (a : Carry.Assign k n) (d : Carry.Data k n) (i : Site n) :
    encode (load a d i).sym = symbol d i := encode_decode _

theorem emit_row (a : Carry.Assign k n) (d : Carry.Data k n)
    (u : Mode n) (g : Shear n) :
    let y := Carry.unpack (k:=k) (m:=n) (emit a (u,g) (Carry.pack d))
    y.aux = d.aux ∧
    ∀ i : Site n, symbol y i =
      if test u (load a d) = true ∧ i = g.dst then
        rowPair g.sign (Carry.tap a d.aux i) (symbol d i) (symbol d g.src)
      else symbol d i := by
  simp only [emit,Carry.unpack_pack]
  refine ⟨rfl,fun i => ?_⟩
  rw [← symbol_encode a (write d _) i,load_write _ _ _ (act_same _ _ _)]
  unfold act
  cases test u (load a d) with
  | false => simpa only [Bool.false_eq_true,false_and,ite_false] using symbol_encode a d i
  | true =>
    by_cases h : i = g.dst
    · subst i
      simp only [ite_true,and_self,Shear.at_dst]
      rfl
    · simp only [ite_true,Shear.off_dst _ _ _ h,h,and_false,ite_false,symbol_encode]

#print axioms canon_sync
#print axioms Shear.mark_act
#print axioms run_map
#print axioms back_length
#print axioms canon_back
#print axioms fan_length
#print axioms canon_fan
#print axioms uncut_iff
#print axioms rot_last
#print axioms rot_next
#print axioms rewind_length
#print axioms sync_rewind
#print axioms rewind_after
#print axioms first_unique
#print axioms first_exists
#print axioms play_guarded
#print axioms execute_cut
#print axioms lengths
#print axioms before_ok
#print axioms after_ok
#print axioms actual_test
#print axioms physical_eval
#print axioms before_wires
#print axioms after_wires
#print axioms power_wires
#print axioms effective_atoms
#print axioms opened_atoms
#print axioms first_atoms
#print axioms emit_row
end ReturnFocus.BeforeAfter
