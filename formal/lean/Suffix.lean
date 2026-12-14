prelude
import Init.Omega
import Init.Data.Bool
import Init.Data.Fin.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.TacticsExtra

/-!
A concrete, suffix-length independent subcompiler for the old tape letters
of the clock-absorption step. A tape is written in order, terminal first.
The only writable port is dirty. The optional control is a separate bit.
Word order is chronological. A terminal swap costs three letters, including
in the singly controlled version.
-/

namespace ReturnFocus.Suffix

abbrev Tape := List Bool
abbrev Data := Bool × Tape

/-- The two full-tape reflections, with centers 0 and 1. -/
def j0 : Tape → Tape
  | [] => []
  | a :: t => a :: t.reverse

def j1 : Tape → Tape
  | [] => []
  | [a] => [a]
  | a :: b :: t => b :: a :: t.reverse

def reflect (c : Bool) (v : Tape) := if c then j1 v else j0 v

@[simp] theorem reflect_length (c : Bool) (v : Tape) :
    (reflect c v).length = v.length := by
  cases v with
  | nil => cases c <;> rfl
  | cons a t => cases t <;> cases c <;> simp [reflect, j0, j1]

@[simp] theorem reflect_twice (c : Bool) (v : Tape) :
    reflect c (reflect c v) = v := by
  cases v with
  | nil => cases c <;> rfl
  | cons a t => cases t <;> cases c <;> simp [reflect, j0, j1]

inductive Gate where
  | jZero | jOne | toHead | toPort

abbrev Word := List Gate

def act : Gate → Data → Data
  | .jZero, (p,t) => (p,j0 t)
  | .jOne, (p,t) => (p,j1 t)
  | .toHead, (p,[]) => (p,[])
  | .toHead, (p,a :: t) => (p, (a ^^ p) :: t)
  | .toPort, (p,[]) => (p,[])
  | .toPort, (p,a :: t) => (p ^^ a, a :: t)

def run : Word → Data → Data
  | [], v => v
  | g :: w, v => run w (act g v)

@[simp] theorem run_cat (u v : Word) (d : Data) :
    run (u ++ v) d = run v (run u d) := by
  induction u generalizing d with
  | nil => rfl
  | cons g u ih => exact ih (act g d)

theorem run_length (w : Word) (d : Data) :
    (run w d).2.length = d.2.length := by
  induction w generalizing d with
  | nil => rfl
  | cons g w ih =>
    rw [run, ih]
    rcases d with ⟨p,t⟩
    cases g with
    | jZero => exact reflect_length false t
    | jOne => exact reflect_length true t
    | toHead => cases t <;> rfl
    | toPort => cases t <;> rfl

/-- Single controlled copy of each of the four letters: the last two are
    Toffoli gates. The control wire is never the borrowed data port. -/
def runZ : Word → (Bool × Data) → Bool × Data
  | [], v => v
  | g :: w, (z,d) => runZ w (z, if z then act g d else d)

theorem runZ_eq (w : Word) (z : Bool) (d : Data) :
    runZ w (z,d) = (z, if z then run w d else d) := by
  induction w generalizing d with
  | nil => cases z <;> rfl
  | cons g w ih => cases z <;> simp [runZ, ih, run]

def L : Word := [.jOne, .jZero]
def R : Word := [.jZero, .jOne]
def X : Word := [.toHead, .toPort, .toHead]

theorem L_eq (p a : Bool) (t : Tape) :
    run L (p,a::t) = (p,t ++ [a]) := by
  cases t <;> simp [L, run, act, j0, j1]

theorem R_eq (p a : Bool) (t : Tape) :
    run R (p,t ++ [a]) = (p,a::t) := by
  cases t <;> simp [R, run, act, j0, j1]

theorem X_eq (p a : Bool) (t : Tape) :
    run X (p,a::t) = (a,p::t) := by
  cases p <;> cases a <;> rfl

def lefts : Nat → Word
  | 0 => []
  | k+1 => L ++ lefts k

def rights : Nat → Word
  | 0 => []
  | k+1 => rights k ++ R

theorem lefts_eq (p : Bool) (u v : Tape) :
    run (lefts u.length) (p,u ++ v) = (p,v ++ u) := by
  induction u generalizing v with
  | nil => simp [lefts, run]
  | cons a u ih =>
    rw [List.length_cons, lefts, run_cat, List.cons_append, L_eq, List.append_assoc, ih]
    simp

theorem rights_eq (p : Bool) (u v : Tape) :
    run (rights u.length) (p,v ++ u) = (p,u ++ v) := by
  induction u generalizing v with
  | nil => simp [rights, run]
  | cons a u ih =>
    have h : v ++ (a::u) = (v ++ [a]) ++ u := by simp
    rw [List.length_cons, rights, run_cat, h, ih, ← List.append_assoc, R_eq]
    simp

/-- Exchange the borrowed port with tape position i. -/
def access (i : Nat) : Word := lefts i ++ X ++ rights i

theorem access_eq (p a : Bool) (u v : Tape) :
    run (access u.length) (p,u ++ a::v) = (a,u ++ p::v) := by
  rw [access, run_cat, run_cat, lefts_eq, List.cons_append, X_eq]
  rw [← List.cons_append, rights_eq]

/-- Exchange positions 0 and i, restoring an arbitrary port. -/
def ends (i : Nat) : Word := X ++ access i ++ X

theorem ends_eq (p a b : Bool) (u v : Tape) :
    run (ends (u.length+1)) (p,a::(u ++ b::v)) = (p,b::(u ++ a::v)) := by
  rw [ends, run_cat, run_cat, X_eq, ← List.cons_append, ← List.length_cons (a:=p)]
  rw [access_eq, List.cons_append, X_eq]

def revFront : Nat → Word
  | 0 => []
  | 1 => []
  | n+2 => ends (n+1) ++ L ++ revFront n ++ R

private theorem snoc (u : Tape) (h : u ≠ []) : ∃ v a, u = v ++ [a] := by
  cases hu : u.reverse with
  | nil =>
    have he := congrArg List.reverse hu
    simp at he
    contradiction
  | cons a v =>
    exact ⟨v.reverse, a, by simpa using congrArg List.reverse hu⟩

theorem revFront_aux (n : Nat) (p : Bool) (u v : Tape) (h : u.length = n) :
    run (revFront n) (p,u ++ v) = (p,u.reverse ++ v) := by
  match n with
  | 0 =>
    have : u = [] := List.length_eq_zero_iff.mp h
    subst u
    rfl
  | 1 =>
    cases u with
    | nil => contradiction
    | cons a u =>
      have : u = [] := List.length_eq_zero_iff.mp (by simp_all)
      subst u
      rfl
  | n+2 =>
    cases u with
    | nil => contradiction
    | cons a t =>
      obtain ⟨m,b,rfl⟩ := snoc t (by intro e; simp [e] at h)
      have hm : m.length = n := by simp at h; omega
      have hf := ends_eq p a b m v
      rw [hm] at hf
      rw [revFront, run_cat, run_cat, run_cat, List.cons_append, List.append_assoc,
        List.singleton_append, hf, L_eq, List.append_assoc, revFront_aux n _ _ _ hm,
        ← List.cons_append, ← List.append_assoc, R_eq]
      simp
termination_by n

theorem revFront_eq (p : Bool) (u v : Tape) :
    run (revFront u.length) (p,u ++ v) = (p,u.reverse ++ v) :=
  revFront_aux _ p u v rfl

/-- Slide the first bit past exactly s bits; return to the starting orientation. -/
def slide : Nat → Word
  | 0 => []
  | k+1 => ends 1 ++ L ++ slide k ++ R

theorem slide_eq (p a : Bool) (u v : Tape) :
    run (slide u.length) (p,a::(u ++ v)) = (p,u ++ a::v) := by
  induction u generalizing v with
  | nil => rfl
  | cons b u ih =>
    have hx : run (ends 1) (p,a::b::(u ++ v)) = (p,b::a::(u ++ v)) :=
      ends_eq p a b [] (u ++ v)
    rw [List.length_cons, slide, run_cat, run_cat, run_cat, List.cons_append, hx, L_eq,
        List.cons_append, List.append_assoc, ih, ← List.cons_append, ← List.append_assoc, R_eq]
    simp

def reverseAll : Word := [.jZero] ++ L

theorem reverseAll_eq (p : Bool) (u : Tape) :
    run reverseAll (p,u) = (p,u.reverse) := by
  cases u with
  | nil => rfl
  | cons a u =>
    rw [reverseAll, run_cat]
    change run L (p,a::u.reverse) = _
    rw [List.reverse_cons, L_eq]

def reverseTail (s : Nat) : Word := reverseAll ++ rights s ++ revFront s
def rollTail (s : Nat) : Word := R ++ slide s

theorem reverseTail_eq (p : Bool) (u v : Tape) :
    run (reverseTail u.length) (p,u ++ v) = (p,u ++ v.reverse) := by
  rw [reverseTail, run_cat, run_cat, reverseAll_eq, List.reverse_append]
  have hr := rights_eq p u.reverse v.reverse
  have hf := revFront_eq p u.reverse v.reverse
  rw [List.length_reverse] at hr hf
  rw [hr, hf, List.reverse_reverse]

theorem rollTail_eq (p a : Bool) (u v : Tape) :
    run (rollTail u.length) (p,u ++ (v ++ [a])) = (p,u ++ a::v) := by
  rw [rollTail, run_cat, ← List.append_assoc, R_eq, slide_eq]

/-- Only the empty-suffix test depends on the old tape length b. -/
def compile (c : Bool) (s b : Nat) : Word :=
  if b = 0 then [] else
  reverseTail s ++ rollTail s ++ (if c then rollTail s else [])

theorem compile_eq (c p : Bool) (u v : Tape) :
    run (compile c u.length v.length) (p,u ++ v) = (p,u ++ reflect c v) := by
  cases v with
  | nil => cases c <;> rfl
  | cons a v =>
    simp only [compile, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
      run_cat, reverseTail_eq, List.reverse_cons, rollTail_eq]
    cases c with
    | false => rfl
    | true =>
      cases v with
      | nil =>
        exact rollTail_eq p a u []
      | cons b v =>
        change run (rollTail u.length) (p,u ++ a::(b::v).reverse) = _
        rw [List.reverse_cons, ← List.cons_append, rollTail_eq]
        rfl

theorem compileZ_eq (c z p : Bool) (u v : Tape) :
    runZ (compile c u.length v.length) (z,p,u ++ v) =
      (z,p,u ++ if z then reflect c v else v) := by
  rw [runZ_eq, compile_eq]
  cases z <;> rfl

@[simp] theorem L_length : L.length = 2 := rfl
@[simp] theorem R_length : R.length = 2 := rfl
@[simp] theorem X_length : X.length = 3 := rfl

@[simp] theorem lefts_length (k : Nat) : (lefts k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lefts, List.length_append, L_length, ih]; omega

@[simp] theorem rights_length (k : Nat) : (rights k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rights, List.length_append, R_length, ih]; omega

@[simp] theorem access_length (i : Nat) : (access i).length = 4*i+3 := by
  simp only [access, List.length_append, lefts_length, rights_length, X_length]
  omega

@[simp] theorem ends_length (i : Nat) : (ends i).length = 4*i+9 := by
  simp only [ends, List.length_append, X_length, access_length]
  omega

theorem revFront_length (s : Nat) : (revFront s).length ≤ s*s + 7*s := by
  match s with
  | 0 => exact Nat.le_refl 0
  | 1 => exact Nat.zero_le _
  | n+2 =>
    have ih := revFront_length n
    rw [revFront, List.length_append, List.length_append, List.length_append,
      L_length, R_length, ends_length, Nat.add_mul, Nat.mul_add n n 2]
    omega
termination_by s

@[simp] theorem slide_length (s : Nat) : (slide s).length = 17*s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [slide, List.length_append, ends_length, L_length, R_length, ih]; omega

theorem reverseTail_length (s : Nat) : (reverseTail s).length ≤ s*s + 9*s + 3 := by
  have ih := revFront_length s
  have h : reverseAll.length = 3 := rfl
  simp only [reverseTail, List.length_append, h, rights_length]
  omega

theorem rollTail_length (s : Nat) : (rollTail s).length = 17*s + 2 := by
  simp only [rollTail, List.length_append, R_length, slide_length]
  omega

theorem compile_length (c : Bool) (s b : Nat) :
    (compile c s b).length ≤ s*s + 43*s + 7 := by
  have h := reverseTail_length s
  unfold compile
  split
  · exact Nat.zero_le _
  · cases c <;> simp only [List.length_append, rollTail_length, Bool.false_eq_true,
      ↓reduceIte, List.length_nil] <;> omega

/-- The numerical allowance for suffix manipulation, with no lower bound on b. -/
theorem compile_budget (c : Bool) (s b : Nat) (hs : 1 ≤ s) :
    (compile c s b).length ≤ 2^7*s^2 := by
  have he := Nat.mul_le_mul_left s hs
  rw [Nat.mul_one] at he
  have h := compile_length c s b
  rw [Nat.pow_two]
  omega

/- Coordinate interpretation. These two letters are exactly i ↦ c - i mod b,
   not the pair of centers -1, 0. The small lengths need no exceptions. -/

theorem reflect_get (c : Bool) (v : Tape) (i : Nat) (hi : i < v.length) :
    (reflect c v)[i]? = v[(v.length + c.toNat - i) % v.length]? := by
  cases v with
  | nil => simp at hi
  | cons a t =>
    cases c with
    | false =>
      cases i with
      | zero => simp [reflect, j0]
      | succ i =>
        simp only [List.length_cons] at hi
        have h : (t.length + 1 + false.toNat - (i+1)) % (t.length+1)
            = (t.length - 1 - i) + 1 := by
          change (t.length+1+0-(i+1)) % (t.length+1) = _
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [List.length_cons, h, reflect, Bool.false_eq_true, ↓reduceIte, j0,
            List.getElem?_cons_succ]
        exact List.getElem?_reverse (by omega)
    | true =>
      cases t with
      | nil =>
        have : i = 0 := by simp at hi; exact hi
        subst i
        simp [reflect, j1]
      | cons b t =>
        simp only [List.length_cons] at hi
        match i with
        | 0 =>
          have h : (t.length+1+1+true.toNat-0) % (t.length+1+1) = 1 := by
            rw [Nat.sub_zero, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by change 1 < _; omega)
          rw [List.length_cons, List.length_cons, h]
          rfl
        | 1 =>
          have h : (t.length+1+1+true.toNat-1) % (t.length+1+1) = 0 := by
            change (t.length+1+1+1-1) % (t.length+1+1) = 0
            simp
          rw [List.length_cons, List.length_cons, h]
          rfl
        | i+2 =>
          have h : (t.length+1+1+true.toNat-(i+2)) % (t.length+1+1)
              = (t.length - 1 - i) + 2 := by
            change (t.length+1+1+1-(i+2)) % (t.length+1+1) = _
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          rw [List.length_cons, List.length_cons, h]
          exact List.getElem?_reverse (by omega)

abbrev Bits (n : Nat) := Fin n → Bool

variable {s b n : Nat}

def index (c : Bool) (i : Fin b) : Fin b :=
  ⟨(b + c.toNat - i.val) % b, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def old (c : Bool) (v : Bits b) : Bits b := fun i => v (index c i)

theorem reflect_ofFn (c : Bool) (v : Bits b) :
    reflect c (List.ofFn v) = List.ofFn (old c v) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < b := by simpa using h2
    have ht := reflect_get c (List.ofFn v) i (by simpa using hi)
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem h1,
      ← List.getElem?_eq_getElem h2, ht, List.length_ofFn]
    have hi' := (index c ⟨i,hi⟩).isLt
    change (b+c.toNat-i) % b < b at hi'
    simp only [List.getElem?_ofFn, hi', hi, ↓reduceDIte]
    rfl

def join (x : Bits s) (y : Bits b) : Bits (s+b) := Fin.addCases x y

theorem join_ofFn (x : Bits s) (y : Bits b) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  have hl : (fun i : Fin s => join x y (i.castLE (Nat.le_add_right s b))) = x := by
    funext i
    exact Fin.addCases_left (motive := fun _ => Bool) (right := y) (left := x) i
  have hr : (fun i : Fin b => join x y (i.natAdd s)) = y := by
    funext i
    exact Fin.addCases_right (motive := fun _ => Bool) (right := y) (left := x) i
  rw [hl,hr]

theorem compile_fin (c p : Bool) (x : Bits s) (y : Bits b) :
    run (compile c s b) (p, List.ofFn (join x y)) =
      (p, List.ofFn (join x (old c y))) := by
  have h := compile_eq c p (List.ofFn x) (List.ofFn y)
  rw [List.length_ofFn, List.length_ofFn, reflect_ofFn] at h
  rw [join_ofFn, join_ofFn]
  exact h

theorem compileZ_fin (c z p : Bool) (x : Bits s) (y : Bits b) :
    runZ (compile c s b) (z,p, List.ofFn (join x y)) =
      (z,p, List.ofFn (join x (if z then old c y else y))) := by
  rw [runZ_eq, compile_fin]
  cases z <;> rfl

/- A typed finite-word action, without truncation or default values.
   It can also be used for the two pulses of the borrowed-control identity. -/

theorem runZ_length (w : Word) (z p : Bool) (t : Tape) :
    (runZ w (z,p,t)).2.2.length = t.length := by
  rw [runZ_eq]
  cases z
  · rfl
  · exact run_length w (p,t)

abbrev State (n : Nat) := Bool × Bool × Bits n

def decode (d : Bool × Data) (h : d.2.2.length = n) : State n :=
  (d.1,d.2.1,fun i => d.2.2[i.val]'(by rw [h]; exact i.isLt))

theorem decode_ofFn (z p : Bool) (t : Bits n)
    (h : (z,p,List.ofFn t).2.2.length = n) :
    decode (z,p,List.ofFn t) h = (z,p,t) := by
  simp [decode]

def execute (w : Word) (v : State n) : State n :=
  decode (runZ w (v.1,v.2.1,List.ofFn v.2.2)) (by rw [runZ_length, List.length_ofFn])

theorem execute_eq (c z p : Bool) (x : Bits s) (y : Bits b) :
    execute (compile c s b) (z,p,join x y) =
      (z,p,join x (if z then old c y else y)) := by
  simp only [execute, compileZ_fin, decode_ofFn]

theorem old_twice (c : Bool) (y : Bits b) : old c (old c y) = y := by
  have h : List.ofFn (old c (old c y)) = List.ofFn y := by
    rw [← reflect_ofFn, ← reflect_ofFn, reflect_twice]
  funext i
  have he := congrArg (fun l : Tape => l[i.val]?) h
  simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using he

/-- Abstract selector interface only: toggle z from the *current* prefix.
    This operation is not counted as one of the four letters. -/
def inject (b : Nat) (f : Bits s → Bool) (v : State (s+b)) : State (s+b) :=
  (v.1 ^^ f (fun i => v.2.2 (i.castAdd b)),v.2)

theorem inject_eq (f : Bits s → Bool) (z p : Bool) (x : Bits s) (y : Bits b) :
    inject b f (z,p,join x y) = (z ^^ f x,p,join x y) := by
  have h : (fun i : Fin s => join x y (i.castAdd b)) = x := by
    funext i
    exact Fin.addCases_left (motive := fun _ => Bool) (right := y) (left := x) i
  simp only [inject, h]

def selected (c : Bool) (b : Nat) (f : Bits s → Bool) (v : State (s+b)) :=
  let pulse := execute (compile c s b)
  pulse (inject b f (pulse (inject b f v)))

theorem selected_eq (c z p : Bool) (f : Bits s → Bool) (x : Bits s) (y : Bits b) :
    selected c b f (z,p,join x y) = (z,p,join x (if f x then old c y else y)) := by
  unfold selected
  simp only [inject_eq, execute_eq]
  cases z <;> cases hf : f x <;> simp [old_twice]

/-- One fixed list of letters works simultaneously for all memory contents,
    both control values and all borrowed-port values. -/
theorem certified (c : Bool) (s b : Nat) :
    ∃ w : Word, w.length ≤ s*s + 43*s + 7 ∧
      (∀ (p : Bool) (x : Bits s) (y : Bits b),
        run w (p,List.ofFn (join x y)) = (p,List.ofFn (join x (old c y)))) ∧
      (∀ (z p : Bool) (x : Bits s) (y : Bits b),
        execute w (z,p,join x y) = (z,p,join x (if z then old c y else y))) :=
  ⟨compile c s b, compile_length c s b, compile_fin c, execute_eq c⟩

#print axioms reflect_get
#print axioms access_eq
#print axioms ends_eq
#print axioms reverseTail_eq
#print axioms rollTail_eq
#print axioms compile_eq
#print axioms compileZ_eq
#print axioms compile_length
#print axioms compile_budget
#print axioms compile_fin
#print axioms compileZ_fin
#print axioms execute_eq
#print axioms selected_eq
#print axioms certified

end ReturnFocus.Suffix
