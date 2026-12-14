prelude
import Init.Data.List.Basic
import Init.Data.Option.Basic
import Init.Data.Nat.Basic
import Init.Data.AC
import Init.RCases
import Init.NotationExtra
import Init.ByCases
import Init.Omega

/-! A guard compiler for arbitrary double transpositions on six named points.
    A physical selector bit is queried at a single address per leaf. Actual
    selector routing, and compilation of a leaf into hardware, are separate. -/

namespace ReturnFocus.Guard

inductive P where
  | a | b | c | d | e | f
open P

/-- Double transposition (a b)(c d). -/
def D : P → P
  | a => b
  | b => a
  | c => d
  | d => c
  | e => e
  | f => f

theorem D_twice (i : P) : D (D i) = i := by cases i <;> rfl

structure Turn where
  go : P → P
  third : ∀ i : P, go (go (go i)) = i

def leftTurn : Turn where
  go
    | a => a
    | b => c
    | c => d
    | d => b
    | e => e
    | f => f
  third := by intro i; cases i <;> rfl

def rightTurn : Turn where
  go
    | a => c
    | b => d
    | c => e
    | d => f
    | e => a
    | f => b
  third := by intro i; cases i <;> rfl

/-- The alphabet can have additional, unnamed points, fixed by each gate. -/
structure Frame (α : Type) where
  pt : P → α
  tag : α → Option P
  decode : ∀ i, tag (pt i) = some i
  encode : ∀ x i, tag x = some i → pt i = x

variable {α X : Type}

def turn (v : Frame α) (r : Turn) : Frame α where
  pt i := v.pt (r.go i)
  tag x := (v.tag x).map (fun i => r.go (r.go i))
  decode := by
    intro i
    simp [v.decode,r.third]
  encode := by
    intro x i hi
    cases hx : v.tag x with
    | none => simp [hx] at hi
    | some j =>
      simp [hx] at hi
      rw [← hi,r.third,v.encode x j hx]

def act (v : Frame α) (x : α) : α :=
  match v.tag x with
  | none => x
  | some i => v.pt (D i)

theorem act_on (v : Frame α) (i : P) : act v (v.pt i) = v.pt (D i) := by
  simp [act,v.decode]

theorem act_twice (v : Frame α) (x : α) : act v (act v x) = x := by
  cases hx : v.tag x with
  | none => simp [act,hx]
  | some i =>
    rw [← v.encode x i hx,act_on,act_on,D_twice]

theorem turn_on (v : Frame α) (r : Turn) (i : P) :
    act (turn v r) (v.pt i) = v.pt (r.go (D (r.go (r.go i)))) := by
  simp [act,turn,v.decode]

/-- [ (a c)(d b), (c d)(e f) ] = (a b)(c d), with both factors involutions. -/
theorem commutator (v : Frame α) (x : α) :
    act (turn v leftTurn) (act (turn v rightTurn)
      (act (turn v leftTurn) (act (turn v rightTurn) x))) = act v x := by
  cases hx : v.tag x with
  | none => simp [act,turn,hx]
  | some i =>
    rw [← v.encode x i hx]
    simp only [turn_on,act_on]
    cases i <;> rfl

/-! Chronological words: only the scratch-free environment is read. -/
abbrev Letter (α : Type) := Nat × Frame α
abbrev Word (α : Type) := List (Letter α)

def run (read : Nat → X → Bool) (x : X) : Word α → α → α
  | [], y => y
  | (i,v) :: rest, y => run read x rest (if read i x then act v y else y)

theorem run_append (read : Nat → X → Bool) (x : X) (u w : Word α) (y : α) :
    run read x (u ++ w) y = run read x w (run read x u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨i,v⟩
    simp only [List.cons_append,run]
    exact ih _

/-- A complete tree with 2^h leaves, starting at selector address i. -/
def tree (v : Frame α) (h i : Nat) : Word α :=
  match h with
  | 0 => [(i,v)]
  | t+1 =>
    let l := tree (turn v leftTurn) t i
    let r := tree (turn v rightTurn) t (i + 2^t)
    r ++ l ++ r ++ l

def good (read : Nat → X → Bool) (x : X) : Nat → Nat → Bool
  | 0, i => read i x
  | t+1, i => good read x t i && good read x t (i+2^t)

theorem tree_semantics (read : Nat → X → Bool) (x : X)
    (v : Frame α) (h i : Nat) (y : α) :
    run read x (tree v h i) y =
      if good read x h i then act v y else y := by
  induction h generalizing v i y with
  | zero => rw [tree,good]; rfl
  | succ h ih =>
    rw [tree,good]
    simp only [run_append,ih]
    cases good read x h i <;> cases good read x h (i+2^h) <;>
      simp [act_twice,commutator]

theorem tree_length (v : Frame α) (h i : Nat) :
    (tree v h i).length = 2^h * 2^h := by
  induction h generalizing v i with
  | zero => rw [tree]; rfl
  | succ h ih =>
    rw [tree]
    simp only [List.length_append,ih,Nat.pow_succ,Nat.mul_two,Nat.mul_add,Nat.add_mul]
    ac_rfl

theorem good_interval (read : Nat → X → Bool) (x : X) (h i : Nat) :
    good read x h i = true ↔
      ∀ j : Nat, i ≤ j → j < i + 2^h → read j x = true := by
  induction h generalizing i with
  | zero =>
    rw [good,Nat.pow_zero]
    constructor
    · intro h j h₁ h₂
      have hj : j = i := by omega
      rw [hj,h]
    · intro h
      exact h i (Nat.le_refl _) (Nat.lt_succ_self _)
  | succ h ih =>
    rw [good,Bool.and_eq_true,ih,ih,Nat.pow_succ]
    constructor
    · intro hl j h₁ h₂
      by_cases hj : j < i + 2^h
      · exact hl.1 j h₁ hj
      · exact hl.2 j (by omega) (by omega)
    · intro h
      constructor
      · intro j hj hk
        exact h j hj (by omega)
      · intro j hj hk
        exact h j (by omega) (by omega)

theorem cover (k : Nat) : ∃ h : Nat, k+1 ≤ 2^h ∧ 2^h ≤ 2*(k+1) := by
  induction k with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨h,h₁,h₂⟩ := ih
    by_cases hh : k+2 ≤ 2^h
    · exact ⟨h,by omega,by omega⟩
    · exact ⟨h+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩

/-- Padding executes an unconditional gate; it never drops a tree leaf. -/
def padded (k : Nat) (read : Nat → X → Bool) (j : Nat) (x : X) :=
  if j < k then read j x else true

theorem padded_ok (read : Nat → X → Bool) (x : X) (k h : Nat) (hc : k ≤ 2^h) :
    good (padded k read) x h 0 = true ↔ ∀ j : Nat, j < k → read j x = true := by
  rw [good_interval]
  constructor
  · intro hg j hj
    have hr := hg j (Nat.zero_le _) (by omega)
    simpa [padded,hj] using hr
  · intro hg j _ _
    by_cases hj : j < k
    · simp [padded,hj,hg j hj]
    · simp [padded,hj]

theorem square_le (k h : Nat) (hc : 2^h ≤ 2*k) :
    2^h * 2^h ≤ 4*k^2 := by
  have e : 2*k*(2*k) = 4*k^2 := by
    rw [show 4 = (2:Nat)*2 by rfl,show k^2 = k*k by simp [Nat.pow_succ]]
    ac_rfl
  exact e ▸ Nat.mul_le_mul hc hc

/-- For any k ≥ 1 and double transposition on six named points, a single
    word works for every assignment of the tests and every target symbol. -/
theorem guarded_double (v : Frame α) (k : Nat) (hk : 0 < k) :
    ∃ w : Word α, w.length ≤ 4*k^2 ∧
      ∀ (read : Nat → X → Bool) (x : X) (y : α),
      ((∀ j : Nat, j < k → read j x = true) →
        run (padded k read) x w y = act v y) ∧
      (¬(∀ j : Nat, j < k → read j x = true) →
        run (padded k read) x w y = y) := by
  obtain ⟨h,h₁,h₂⟩ := cover (k-1)
  rw [show k-1+1 = k by omega] at h₁ h₂
  refine ⟨tree v h 0,?_,?_⟩
  · rw [tree_length]
    exact square_le k h h₂
  · intro read x y
    rw [tree_semantics]
    constructor
    · intro all
      exact ite_eq_left ((padded_ok read x k h h₁).mpr all)
    · intro notAll
      exact ite_eq_right (fun eq => notAll ((padded_ok read x k h h₁).mp eq))

/-- The empty conjunction costs a single unconditional instruction. -/
theorem guarded_empty (v : Frame α) :
    ∃ w : Word α, w.length = 1 ∧
      ∀ (read : Nat → X → Bool) (x : X) (y : α),
        run (padded 0 read) x w y = act v y := by
  exact ⟨[(0,v)],rfl,fun _ _ _ => rfl⟩

/-! A finite factorization into double transpositions, with one common guard. -/
def product : List (Frame α) → α → α
  | [], y => y
  | v :: vs, y => product vs (act v y)

def forest (h : Nat) : List (Frame α) → Word α
  | [] => []
  | v :: vs => tree v h 0 ++ forest h vs

theorem forest_semantics (read : Nat → X → Bool) (x : X) (h : Nat)
    (vs : List (Frame α)) (y : α) :
    run read x (forest h vs) y =
      if good read x h 0 then product vs y else y := by
  induction vs generalizing y with
  | nil => simp [forest,run,product]
  | cons v vs ih =>
    rw [forest,run_append,tree_semantics,ih,product]
    cases good read x h 0 <;> rfl

theorem forest_length (h : Nat) (vs : List (Frame α)) :
    (forest h vs).length = vs.length * (2^h * 2^h) := by
  induction vs with
  | nil => simp [forest]
  | cons v vs ih =>
    simp only [forest,List.length_append,tree_length,ih,List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem guarded_product (vs : List (Frame α)) (k : Nat) (hk : 0 < k) :
    ∃ w : Word α, w.length ≤ vs.length * (4*k^2) ∧
      ∀ (read : Nat → X → Bool) (x : X) (y : α),
      ((∀ j : Nat, j < k → read j x = true) →
        run (padded k read) x w y = product vs y) ∧
      (¬(∀ j : Nat, j < k → read j x = true) →
        run (padded k read) x w y = y) := by
  obtain ⟨h,h₁,h₂⟩ := cover (k-1)
  rw [show k-1+1 = k by omega] at h₁ h₂
  refine ⟨forest h vs,?_,?_⟩
  · rw [forest_length]
    exact Nat.mul_le_mul_left _ (square_le k h h₂)
  · intro read x y
    rw [forest_semantics]
    constructor
    · intro all
      exact ite_eq_left ((padded_ok read x k h h₁).mpr all)
    · intro notAll
      exact ite_eq_right (fun eq => notAll ((padded_ok read x k h h₁).mp eq))

def tri : Turn where
  go
    | a => b
    | b => e
    | c => c
    | d => d
    | e => a
    | f => f
  third := by intro i; cases i <;> rfl

def cycle3 (v : Frame α) (x : α) : α :=
  match v.tag x with
  | none => x
  | some i => v.pt (tri.go i)

/-- (a b)(c d) after (b e)(c d) realizes the three-cycle (a b e). -/
theorem two_doubles (v : Frame α) (x : α) :
    product [turn v tri,v] x = cycle3 v x := by
  cases hx : v.tag x with
  | none => simp [product,act,turn,cycle3,hx]
  | some i =>
    rw [← v.encode x i hx]
    simp only [product,turn_on,act_on,cycle3,v.decode]
    cases i <;> rfl

theorem guarded_three (v : Frame α) (k : Nat) (hk : 0 < k) :
    ∃ w : Word α, w.length ≤ 8*k^2 ∧
      ∀ (read : Nat → X → Bool) (x : X) (y : α),
      ((∀ j : Nat, j < k → read j x = true) →
        run (padded k read) x w y = cycle3 v y) ∧
      (¬(∀ j : Nat, j < k → read j x = true) →
        run (padded k read) x w y = y) := by
  obtain ⟨w,hw,hr⟩ := guarded_product (X := X) [turn v tri,v] k hk
  change w.length ≤ 2 * (4*k^2) at hw
  rw [← Nat.mul_assoc,show (2:Nat)*4 = 8 by rfl] at hw
  refine ⟨w,hw,?_⟩
  intro read x y
  rw [← two_doubles]
  exact hr read x y

/-! Factoring one double transposition into two perfect matchings. -/
def M : P → P
  | a => c
  | b => d
  | c => a
  | d => b
  | e => f
  | f => e

def N : P → P
  | a => d
  | b => c
  | c => b
  | d => a
  | e => f
  | f => e

structure Outside (v : Frame α) where
  mate : α → α
  off : ∀ x, v.tag x = none → v.tag (mate x) = none
  twice : ∀ x, v.tag x = none → mate (mate x) = x
  free : ∀ x, v.tag x = none → mate x ≠ x

def extend (v : Frame α) (o : Outside v) (g : P → P) (x : α) : α :=
  match v.tag x with
  | none => o.mate x
  | some i => v.pt (g i)

def Perfect (g : α → α) : Prop := ∀ x, g (g x) = x ∧ g x ≠ x

theorem perfect_extend (v : Frame α) (o : Outside v)
    (g : P → P) (hp : Perfect g) : Perfect (extend v o g) := by
  intro x
  cases hx : v.tag x with
  | none => simp [extend,hx,o.off x hx,o.twice x hx,o.free x hx]
  | some i =>
    have hn : v.pt (g i) ≠ v.pt i := by
      intro h
      have ht := congrArg v.tag h
      rw [v.decode,v.decode] at ht
      exact (hp i).2 (Option.some.inj ht)
    rw [← v.encode x i hx]
    simp [extend,v.decode,(hp i).1,hn]

theorem matching_pair (v : Frame α) (o : Outside v) :
    Perfect (extend v o M) ∧ Perfect (extend v o N) ∧
    ∀ x, extend v o M (extend v o N x) = act v x := by
  constructor
  · apply perfect_extend
    intro x
    cases x <;> simp [M]
  constructor
  · apply perfect_extend
    intro x
    cases x <;> simp [N]
  intro x
  cases hx : v.tag x with
  | none => simp [extend,act,hx,o.off x hx,o.twice x hx]
  | some i =>
    simp only [extend,act,hx,v.decode]
    cases i <;> rfl

/-- A concrete 64-letter alphabet, six named sites and 29 other pairs. -/
abbrev Alpha64 := Sum P (Bool × Fin 29)

def six64 : Frame Alpha64 where
  pt := Sum.inl
  tag
    | .inl i => some i
    | .inr _ => none
  decode := by intro i; rfl
  encode := by
    intro x i h
    cases x <;> simp at h
    rw [h]

def rest64 : Outside six64 where
  mate
    | .inl i => .inl i
    | .inr (u,j) => .inr (!u,j)
  off := by intro x h; cases x <;> simp [six64] at *
  twice := by intro x h; cases x <;> simp [six64] at *
  free := by
    intro x h
    rcases x with i | ⟨u,j⟩
    · simp [six64] at h
    · cases u <;> simp

theorem matching_64 :
    Perfect (extend six64 rest64 M) ∧ Perfect (extend six64 rest64 N) ∧
    ∀ x, extend six64 rest64 M (extend six64 rest64 N x) = act six64 x :=
  matching_pair six64 rest64

/-! Connecting the matching implementation to all leaves of the tree. -/
theorem unnamed_turn (v : Frame α) (r : Turn) (x : α) :
    (turn v r).tag x = none ↔ v.tag x = none := by
  cases hx : v.tag x <;> simp [turn,hx]

def moveOutside {v : Frame α} (o : Outside v) (r : Turn) : Outside (turn v r) where
  mate := o.mate
  off := by
    intro x hx
    rw [unnamed_turn] at hx ⊢
    exact o.off x hx
  twice := by
    intro x hx
    rw [unnamed_turn] at hx
    exact o.twice x hx
  free := by
    intro x hx
    rw [unnamed_turn] at hx
    exact o.free x hx

structure Matching (α : Type) where
  gate : α → α
  cert : Perfect gate

abbrev MWord (α : Type) := List (Nat × Matching α)
def runM (read : Nat → X → Bool) (x : X) : MWord α → α → α
  | [], y => y
  | (i,g) :: rest, y => runM read x rest (if read i x then g.gate y else y)

theorem runM_append (read : Nat → X → Bool) (x : X) (u w : MWord α) (y : α) :
    runM read x (u ++ w) y = runM read x w (runM read x u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨i,v⟩
    simp only [List.cons_append,runM]
    exact ih _

def matchingTree (v : Frame α) (o : Outside v) (h i : Nat) : MWord α :=
  match h with
  | 0 =>
    [(i,⟨extend v o N,(matching_pair v o).2.1⟩),
     (i,⟨extend v o M,(matching_pair v o).1⟩)]
  | t+1 =>
    let l := matchingTree (turn v leftTurn) (moveOutside o leftTurn) t i
    let r := matchingTree (turn v rightTurn) (moveOutside o rightTurn) t (i+2^t)
    r ++ l ++ r ++ l

theorem matchingTree_ok (read : Nat → X → Bool) (x : X) (v : Frame α)
    (o : Outside v) (h i : Nat) (y : α) :
    runM read x (matchingTree v o h i) y = run read x (tree v h i) y := by
  induction h generalizing v i y with
  | zero =>
    rw [matchingTree,tree]
    simp only [runM,run]
    cases read i x
    · rfl
    · exact (matching_pair v o).2.2 y
  | succ h ih =>
    rw [matchingTree,tree]
    simp only [runM_append,run_append,ih]

theorem matchingTree_length (v : Frame α) (o : Outside v) (h i : Nat) :
    (matchingTree v o h i).length = 2*(tree v h i).length := by
  induction h generalizing v i with
  | zero => rw [matchingTree,tree]; rfl
  | succ h ih =>
    rw [matchingTree,tree]
    simp only [List.length_append,ih,Nat.mul_add]

theorem guarded_matchings (v : Frame α) (o : Outside v) (k : Nat) (hk : 0 < k) :
    ∃ w : MWord α, w.length ≤ 8*k^2 ∧
      ∀ (read : Nat → X → Bool) (x : X) (y : α),
      ((∀ j : Nat, j < k → read j x = true) →
        runM (padded k read) x w y = act v y) ∧
      (¬(∀ j : Nat, j < k → read j x = true) →
        runM (padded k read) x w y = y) := by
  obtain ⟨h,h₁,h₂⟩ := cover (k-1)
  rw [show k-1+1 = k by omega] at h₁ h₂
  refine ⟨matchingTree v o h 0,?_,?_⟩
  · rw [matchingTree_length,tree_length]
    have sq := square_le k h h₂
    omega
  · intro read x y
    rw [matchingTree_ok,tree_semantics]
    constructor
    · intro all
      exact ite_eq_left ((padded_ok read x k h h₁).mpr all)
    · intro notAll
      exact ite_eq_right (fun eq => notAll ((padded_ok read x k h h₁).mp eq))

#print axioms commutator
#print axioms tree_semantics
#print axioms tree_length
#print axioms padded_ok
#print axioms guarded_double
#print axioms guarded_empty
#print axioms forest_length
#print axioms guarded_product
#print axioms two_doubles
#print axioms guarded_three
#print axioms matching_pair
#print axioms matching_64
#print axioms matchingTree_ok
#print axioms matchingTree_length
#print axioms guarded_matchings

end ReturnFocus.Guard
