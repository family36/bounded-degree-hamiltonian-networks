import Std
import Guard
import Rom
import Hierarchy

/- A one-bit query compiler from bounded-depth formulae, using three
   uninitialized target bits. Bounded reachability supplies the formula
   from a finite selector description. -/
namespace ReturnFocus.Formula
open ReturnFocus.Guard

variable {n b : Nat} {α : Type}

abbrev Bits (n : Nat) := Fin n → Bool
inductive Expr (n : Nat)
  | lit : Fin n → Expr n
  | top : Expr n
  | neg : Expr n → Expr n
  | conj : Expr n → Expr n → Expr n
  | disj : Expr n → Expr n → Expr n

def val (x : Bits n) : Expr n → Bool
  | .lit i => x i
  | .top => true
  | .neg e => !(val x e)
  | .conj e f => val x e && val x f
  | .disj e f => val x e || val x f

def depth : Expr n → Nat
  | .lit _ => 0
  | .top => 0
  | .neg e => depth e + 1
  | .conj e f => max (depth e) (depth f) + 1
  | .disj e f => max (depth e) (depth f) + 1

def read (i : Nat) (x : Bits n) := if h : i < n then x ⟨i,h⟩ else true

/-- Conjunction by commutator. Disjunction uses complemented subqueries. -/
def code (v : Frame α) : Expr n → Word α
  | .lit i => [(i.val,v)]
  | .top => [(n,v)]
  | .neg e => code v e ++ [(n,v)]
  | .conj e f =>
    let l := code (turn v leftTurn) e
    let r := code (turn v rightTurn) f
    r ++ l ++ r ++ l
  | .disj e f =>
    let l := code (turn v leftTurn) e ++ [(n,turn v leftTurn)]
    let r := code (turn v rightTurn) f ++ [(n,turn v rightTurn)]
    r ++ l ++ r ++ l ++ [(n,v)]

theorem code_ok (x : Bits n) (e : Expr n) (v : Frame α) (y : α) :
    Guard.run read x (code v e) y = if val x e then act v y else y := by
  have he : read n x = true := by simp [read]
  induction e generalizing v y with
  | lit i => simp [code,Guard.run,val,read,i.isLt]; rfl
  | top => simp [code,Guard.run,val,he]
  | neg e ih =>
    rw [code,Guard.run_append,ih]
    cases h : val x e <;> simp [val,h,Guard.run,he,act_twice]
  | conj e f ie jf =>
    rw [code]
    simp only [Guard.run_append,ie,jf,val]
    by_cases hx : val x e = true <;> by_cases hy : val x f = true <;>
      simp [hx,hy,act_twice,commutator]
  | disj e f ie jf =>
    rw [code]
    simp only [Guard.run_append,ie,jf,val,Guard.run,he,↓reduceIte]
    by_cases hx : val x e = true <;> by_cases hy : val x f = true <;>
      simp [hx,hy,act_twice,commutator]

theorem code_size (e : Expr n) (v : Frame α) :
    (code v e).length + 2 ≤ 3 * 4^(depth e) := by
  induction e generalizing v with
  | lit i => simp [code,depth]
  | top => simp [code,depth]
  | neg e ih =>
    have he := ih v
    simp only [code,depth,List.length_append,List.length_singleton,Nat.pow_succ]
    omega
  | conj e f ie jf | disj e f ie jf =>
    have he := ie (turn v leftTurn)
    have hf := jf (turn v rightTurn)
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_max_left (depth e) (depth f))
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_max_right (depth e) (depth f))
    rw [code,depth,Nat.pow_succ]
    simp only [List.length_append,List.length_singleton]
    omega

abbrev Triple := Bool × Bool × Bool

/-- Act on the first bit for each prescribed value of the second. -/
def half (b : Bool) : Frame Triple where
  pt
    | .a => (false,b,false)
    | .b => (true,b,false)
    | .c => (false,b,true)
    | .d => (true,b,true)
    | .e => (false,!b,false)
    | .f => (true,!b,false)
  tag
    | (a,c,d) => if c = b then
        if d then if a then some .d else some .c
        else if a then some .b else some .a
      else if d then none else if a then some .f else some .e
  decode := by intro i; cases b <;> cases i <;> rfl
  encode := by
    rintro ⟨a,c,d⟩ i
    cases a <;> cases c <;> cases d <;> cases b <;>
      simp <;> intro h <;> subst i <;> rfl

theorem both (a b c : Bool) :
    act (half true) (act (half false) (a,b,c)) = (!a,b,c) := by
  cases a <;> cases b <;> cases c <;> rfl

def query (e : Expr n) : Word Triple := code (half false) e ++ code (half true) e

theorem query_ok (x : Bits n) (e : Expr n) (a b c : Bool) :
    Guard.run read x (query e) (a,b,c) = (a ^^ val x e,b,c) := by
  rw [query,Guard.run_append,code_ok,code_ok]
  cases val x e <;> simp [both]

theorem query_size (e : Expr n) :
    (query e).length ≤ 6 * 4^(depth e) := by
  have h1 := code_size e (half false)
  have h2 := code_size e (half true)
  rw [query,List.length_append]
  omega

/-- Parallel OR, indexed by all b-bit configurations. -/
def anyBits : (b : Nat) → (Bits b → Expr n) → Expr n
  | 0, f => f (fun _ => false)
  | b+1, f => .disj
      (anyBits b (fun x => f (Fin.cases false x)))
      (anyBits b (fun x => f (Fin.cases true x)))

theorem anyBits_ok (x : Bits n) (f : Bits b → Expr n) :
    val x (anyBits b f) = true ↔ ∃ i, val x (f i) = true := by
  induction b with
  | zero =>
    rw [anyBits]
    constructor
    · intro h; exact ⟨_,h⟩
    · rintro ⟨i,h⟩
      have hi : i = fun _ => false := by funext j; exact Fin.elim0 j
      rwa [hi] at h
  | succ b ih =>
    rw [anyBits,val,Bool.or_eq_true,ih,ih]
    constructor
    · rintro (⟨i,h⟩|⟨i,h⟩)
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
    · rintro ⟨i,h⟩
      have hi : i = Fin.cases (i 0) (fun j => i j.succ) := by
        funext k
        cases k using Fin.cases <;> simp
      rw [hi] at h
      cases he : i 0 with
      | false => left; rw [he] at h; exact ⟨_,h⟩
      | true => right; rw [he] at h; exact ⟨_,h⟩

theorem anyBits_depth (f : Bits b → Expr n) (d : Nat) (h : ∀ i, depth (f i) ≤ d) :
    depth (anyBits b f) ≤ d + b := by
  induction b with
  | zero => exact h _
  | succ b ih =>
    have hl := ih (fun x => f (Fin.cases false x)) (fun _ => h _)
    have hr := ih (fun x => f (Fin.cases true x)) (fun _ => h _)
    rw [anyBits,depth]
    omega

def reach (edge : Bits b → Bits b → Expr n) : Nat → Bits b → Bits b → Expr n
  | 0, u, v => edge u v
  | t+1, u, v => anyBits b (fun w => .conj (reach edge t u w) (reach edge t w v))

def iter (f : α → α) : Nat → α → α
  | 0, y => y
  | t+1, y => f (iter f t y)

theorem iter_add (f : α → α) (k l : Nat) (y : α) :
    iter f (k+l) y = iter f l (iter f k y) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.add_succ, iter, ih, iter]

theorem reach_ok (edge : Bits b → Bits b → Expr n) (x : Bits n) (f : Bits b → Bits b)
    (he : ∀ u v, val x (edge u v) = true ↔ f u = v) (t : Nat) (u v : Bits b) :
    val x (reach edge t u v) = true ↔ iter f (2^t) u = v := by
  induction t generalizing u v with
  | zero => exact he _ _
  | succ t ih =>
    rw [reach,anyBits_ok,Nat.pow_succ,Nat.mul_two,iter_add]
    simp only [val,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨w,hw,hv⟩; rwa [hw]
    · intro hh; exact ⟨_,rfl,hh⟩

theorem reach_depth (edge : Bits b → Bits b → Expr n)
    (he : ∀ u v, depth (edge u v) ≤ 1) (t : Nat) (u v : Bits b) :
    depth (reach edge t u v) ≤ 1 + t*(b+1) := by
  induction t generalizing u v with
  | zero => simpa [reach] using he u v
  | succ t ih =>
    rw [reach,Nat.succ_mul]
    exact Nat.le_trans (anyBits_depth _ (1+t*(b+1)+1) (by
      intro w; rw [depth]; have := ih u w; have := ih w v; omega)) (by omega)


/- Concrete lowering of the double transposition on three wires. The fourth
   bit is arbitrary. An indexed input is only ever read, never changed. -/
abbrev Regs := Triple × Bool

inductive Gate
  | swapB | swapC | xorB | xorC | notB | notC | toAux | applyAux

def gate (bit : Bool) (g : Gate) (x : Regs) : Regs :=
  let ((a,b,c),d) := x
  match g with
  | .swapB => ((b,a,c),d)
  | .swapC => ((c,b,a),d)
  | .xorB => ((a,b ^^ a,c),d)
  | .xorC => ((a,b,c ^^ a),d)
  | .notB => ((a,!b,c),d)
  | .notC => ((a,b,!c),d)
  | .toAux => ((a,b,c),d ^^ (b && c))
  | .applyAux => ((a ^^ (bit && d),b,c),d)

def play (bit : Bool) : List Gate → Regs → Regs
  | [], x => x
  | g::gs, x => play bit gs (gate bit g x)

theorem play_append (bit : Bool) (u w : List Gate) (x : Regs) :
    play bit (u ++ w) x = play bit w (play bit u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i l ih => exact ih _

def pivot (x y : Triple) : List Gate :=
  if x.1 != y.1 then [] else if x.2.1 != y.2.1 then [.swapB] else [.swapC]

def align (x y : Triple) : List Gate :=
  (if x.2.1 != y.2.1 then [Gate.xorB] else []) ++
    (if x.2.2 != y.2.2 then [Gate.xorC] else [])

def flip (x : Triple) : List Gate :=
  (if x.2.1 then [] else [Gate.notB]) ++
    (if x.2.2 then [] else [Gate.notC])

def prepare (x y : Triple) : List Gate :=
  let p := pivot x y
  let a := align (play false p (x,false)).1 (play false p (y,false)).1
  p ++ a ++ flip (play false (p ++ a) (x,false)).1

def exchange (x y : Triple) : List Gate :=
  if x = y then [] else
  let p := prepare x y
  p ++ [.toAux,.applyAux,.toAux,.applyAux] ++ p.reverse

def transpose (x y u : Triple) : Triple :=
  if u = x then y else if u = y then x else u

set_option maxHeartbeats 1500000 in
theorem exchange_ok : ∀ x y u : Triple, ∀ bit d : Bool,
    play bit (exchange x y) (u,d) =
      (if bit then transpose x y u else u,d) := by
  have aux : ∀ a b c i j k l m n bit d : Bool,
      play bit (exchange (a,b,c) (i,j,k)) ((l,m,n),d) =
        (if bit then transpose (a,b,c) (i,j,k) (l,m,n) else (l,m,n),d) := by
    decide +kernel
  rintro ⟨a,b,c⟩ ⟨i,j,k⟩ ⟨l,m,n⟩ bit d
  exact aux a b c i j k l m n bit d

theorem exchange_size (x y : Triple) : (exchange x y).length ≤ 14 := by
  have hp : (pivot x y).length ≤ 1 := by
    unfold pivot; split <;> simp_all; split <;> simp
  have ha (x y : Triple) : (align x y).length ≤ 2 := by
    unfold align; split <;> split <;> simp
  have hf (x : Triple) : (flip x).length ≤ 2 := by
    unfold flip; split <;> split <;> simp
  have pp : (prepare x y).length ≤ 5 := by
    unfold prepare
    simp only [List.length_append]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hp (ha _ _)) (hf _)) (by decide)
  unfold exchange
  split
  · simp
  · simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    omega

theorem tag_eq (v : Frame Triple) (u : Triple) (i : P) :
    u = v.pt i ↔ v.tag u = some i :=
  ⟨fun h => by rw [h, v.decode], fun h => (v.encode u i h).symm⟩

theorem two_exchanges (v : Frame Triple) (u : Triple) :
    transpose (v.pt .c) (v.pt .d) (transpose (v.pt .a) (v.pt .b) u) = act v u := by
  cases h : v.tag u with
  | none => simp [transpose,tag_eq,act,h]
  | some j =>
    rw [← v.encode u j h,act_on]
    cases j <;> simp [transpose,tag_eq,v.decode,D]

def leaf (v : Frame Triple) :=
  exchange (v.pt .a) (v.pt .b) ++ exchange (v.pt .c) (v.pt .d)

theorem leaf_ok (v : Frame Triple) (u : Triple) (bit d : Bool) :
    play bit (leaf v) (u,d) = (if bit then act v u else u,d) := by
  rw [leaf,play_append,exchange_ok,exchange_ok]
  cases bit <;> simp [two_exchanges]

abbrev Instructions := List (Nat × Gate)

def execute (x : Bits n) : Instructions → Regs → Regs
  | [], z => z
  | (i,g)::w, z => execute x w (gate (read i x) g z)

theorem execute_append (x : Bits n) (u w : Instructions) (z : Regs) :
    execute x (u ++ w) z = execute x w (execute x u z) := by
  induction u generalizing z with
  | nil => rfl
  | cons g l ih => obtain ⟨i,j⟩ := g; exact ih _

theorem one_bit (x : Bits n) (i : Nat) (g : List Gate) (z : Regs) :
    execute x (g.map (Prod.mk i)) z = play (read i x) g z := by
  induction g generalizing z with
  | nil => rfl
  | cons g gs ih => exact ih _

def lower (w : Word Triple) : Instructions :=
  w.flatMap (fun q => (leaf q.2).map (Prod.mk q.1))

theorem lower_ok (x : Bits n) (w : Word Triple) (d : Bool) (u : Triple) :
    execute x (lower w) (u,d) = (Guard.run read x w u,d) := by
  induction w generalizing u with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨i,v⟩ := g
    rw [lower,List.flatMap_cons,execute_append,one_bit,leaf_ok,Guard.run]
    exact ih _

theorem lower_size (w : Word Triple) : (lower w).length ≤ 28 * w.length := by
  induction w with
  | nil => simp [lower]
  | cons g w ih =>
    obtain ⟨i,v⟩ := g
    have hv : (leaf v).length ≤ 28 := by
      rw [leaf,List.length_append]
      exact Nat.add_le_add (exchange_size _ _) (exchange_size _ _)
    unfold lower at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    omega

theorem physical_query (e : Expr n) :
    ∃ w : Instructions, w.length ≤ 168 * 4^(depth e) ∧
      ∀ (x : Bits n) (a b c d : Bool),
        execute x w ((a,b,c),d) = ((a ^^ val x e,b,c),d) := by
  refine ⟨lower (query e),?_,?_⟩
  · have := query_size e
    have := lower_size (query e)
    omega
  · intro x a b c d
    rw [lower_ok,query_ok]

/-- A selector with b-bit configurations, t squarings and depth-one edges
    yields a fixed NOT/SWAP/CNOT/Toffoli sequence. A literal address here is
    direct access to a clock bit (or constant); routing to the port is separate. -/
theorem selector_word (edge : Bits b → Bits b → Expr n)
    (he : ∀ u v, depth (edge u v) ≤ 1)
    (step : Bits n → Bits b → Bits b)
    (hs : ∀ x u v, val x (edge u v) = true ↔ step x u = v)
    (t : Nat) (start accept : Bits b) :
    ∃ w : Instructions, w.length ≤ 168 * 4^(1+t*(b+1)) ∧
      ∀ (x : Bits n) (a i j d : Bool),
        execute x w ((a,i,j),d) =
          ((a ^^ val x (reach edge t start accept),i,j),d) ∧
        (val x (reach edge t start accept) = true ↔ iter (step x) (2^t) start = accept) := by
  obtain ⟨w,hw,hx⟩ := physical_query (reach edge t start accept)
  refine ⟨w, Nat.le_trans hw (Nat.mul_le_mul_left 168
    (Nat.pow_le_pow_right (by decide) (reach_depth _ he _ _ _))), ?_⟩
  exact fun x a i j d => ⟨hx x a i j d,reach_ok _ _ _ (hs x) _ _ _⟩


/- All indices are now replaced by walks using only the two tape
   reflections about 0 and 1 and a single read terminal. -/
open ClockROM
variable {t : Nat}

inductive Op
  | refl0 | refl1 | here (g : Gate) | constOne (g : Gate)

abbrev Machine (t : Nat) := Tape t × Regs

def reflectOne (i : Ix t) := negIndex (negIndex i).rev

def invoke : Op → Machine t → Machine t
  | .refl0, (a,r) => (fun i => a (negIndex i),r)
  | .refl1, (a,r) => (fun i => a (reflectOne i),r)
  | .here g, (a,r) => (a,gate (a 0) g r)
  | .constOne g, (a,r) => (a,gate true g r)

def operate : List Op → Machine t → Machine t
  | [], x => x
  | u::us, x => operate us (invoke u x)

theorem operate_append (u w : List Op) (x : Machine t) :
    operate (u ++ w) x = operate w (operate u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih _

def walk : Nat → List Op
  | 0 => []
  | i+1 => [.refl1,.refl0] ++ walk i

def back : Nat → List Op
  | 0 => []
  | i+1 => back i ++ [.refl0,.refl1]

theorem walk_ok (i : Nat) (a : Tape t) (r : Regs) :
    operate (walk i) (a,r) = (fun j => a (forward i j),r) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [walk,operate_append]
    simp only [operate,invoke,reflectOne,negIndex_twice,ih,forward,nextIx]

theorem back_ok (i : Nat) (a : Tape t) (r : Regs) :
    operate (back i) (a,r) = (fun j => a (backward i j),r) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [back,operate_append,ih]
    simp only [operate,invoke,reflectOne,negIndex_twice,backward,prevIx]

theorem walks_cost (i : Nat) : (walk i).length = 2*i ∧ (back i).length = 2*i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [walk,back]
    simp only [List.length_append,List.length_cons,List.length_nil,ih.1,ih.2]
    constructor <;> omega

def access (n i : Nat) (g : Gate) : List Op :=
  if i < n then walk i ++ [.here g] ++ back i else [.constOne g]

theorem access_ok (hn : n ≤ t+1) (i : Nat) (g : Gate) (a : Tape t) (r : Regs) :
    operate (access n i g) (a,r) = (a,gate (read i (front hn a)) g r) := by
  unfold access
  split
  next h =>
    rw [operate_append,operate_append,walk_ok]
    simp only [operate,invoke,back_ok,forward_backward,forward_origin i (show i < t+1 by omega)]
    simp [read,h,front]
  next h => simp [read,h,operate,invoke]

def compile (n : Nat) (w : Instructions) :=
  w.flatMap (fun q => access n q.1 q.2)

theorem compile_ok (hn : n ≤ t+1) (w : Instructions) (a : Tape t) (r : Regs) :
    operate (compile n w) (a,r) = (a,execute (front hn a) w r) := by
  induction w generalizing r with
  | nil => rfl
  | cons q w ih =>
    obtain ⟨i,g⟩ := q
    rw [compile,List.flatMap_cons,operate_append,access_ok hn,execute]
    exact ih _

theorem compile_size (n : Nat) (w : Instructions) :
    (compile n w).length ≤ (4*n+1) * w.length := by
  induction w with
  | nil => simp [compile]
  | cons q w ih =>
    obtain ⟨i,g⟩ := q
    have he : (access n i g).length ≤ 4*n+1 := by
      unfold access
      split
      · rw [List.length_append,List.length_append,(walks_cost i).1,(walks_cost i).2]
        simp; omega
      · simp
    unfold compile at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

/-- Four port bits, all arbitrary, one terminal, no random-access gate.
    The word is independent of the entire suffix length and its contents. -/
theorem terminal_selector (edge : Bits b → Bits b → Expr n)
    (he : ∀ u v, depth (edge u v) ≤ 1)
    (step : Bits n → Bits b → Bits b)
    (hs : ∀ x u v, val x (edge u v) = true ↔ step x u = v)
    (k : Nat) (start accept : Bits b) :
    ∃ W : List Op, W.length ≤ (4*n+1) * (168 * 4^(1+k*(b+1))) ∧
      ∀ (t : Nat) (hn : n ≤ t+1) (x : Tape t) (a i j d : Bool),
        operate W (x,(a,i,j),d) =
          (x,(a ^^ val (front hn x) (reach edge k start accept),i,j),d) ∧
        (val (front hn x) (reach edge k start accept) = true ↔
          iter (step (front hn x)) (2^k) start = accept) := by
  obtain ⟨w,hw,hx⟩ := selector_word _ he _ hs k start accept
  refine ⟨compile n w,Nat.le_trans (compile_size _ _) (Nat.mul_le_mul_left _ hw),?_⟩
  intro t hn x a i j d
  obtain ⟨h1,h2⟩ := hx (front hn x) a i j d
  rw [compile_ok hn,h1]
  exact ⟨rfl,h2⟩


/-- A selector's read-head position, control, work tape and nonuniform
    constants are all part of its b-bit configuration, not the physical cube. -/
inductive Branch (n b : Nat)
  | go : Bits b → Branch n b
  | ask : Fin n → Bits b → Bits b → Branch n b

def move (prog : Bits b → Branch n b) (x : Bits n) (u : Bits b) : Bits b :=
  match prog u with
  | .go v => v
  | .ask i v w => if x i then w else v

noncomputable def edgeFn (prog : Bits b → Branch n b) (u v : Bits b) : Expr n := by
  classical
  exact match prog u with
  | .go y => if y = v then .top else .neg .top
  | .ask i y z =>
    if y = v then (if z = v then .top else .neg (.lit i))
    else (if z = v then .lit i else .neg .top)

theorem edgeFn_ok (prog : Bits b → Branch n b) (x : Bits n) (u v : Bits b) :
    val x (edgeFn prog u v) = true ↔ move prog x u = v := by
  unfold edgeFn move
  cases prog u with
  | go y => by_cases hy : y = v <;> simp [hy,val]
  | ask i y z =>
    by_cases hy : y = v <;> by_cases hz : z = v <;> cases hi : x i <;>
      simp [hy,hz,hi,val]

theorem edgeFn_depth (prog : Bits b → Branch n b) (u v : Bits b) :
    depth (edgeFn prog u v) ≤ 1 := by
  unfold edgeFn
  cases prog u with
  | go y => by_cases hy : y = v <;> simp [hy,depth]
  | ask i y z => by_cases hy : y = v <;> by_cases hz : z = v <;> simp [hy,hz,depth]

theorem exponent_bound {a K k : Nat} (hk : k ≤ K*(2*a+1)) (hb : b ≤ K*(2*a+1)) :
    (4*Hierarchy.s a+1) * (168 * 4^(1+k*(b+1))) ≤
      Hierarchy.budget (14+2*K*(K+1)) a := by
  let e := 2*a+1
  have hu := Hierarchy.clock_bits a
  have hv : 0 < 2^e := Nat.pow_pos (by decide)
  have h1 : 4*Hierarchy.s a+1 ≤ 2^(e+3) := by
    rw [Nat.pow_add]
    change Hierarchy.s a ≤ 2^e at hu
    omega
  have h2 := Nat.mul_le_mul h1 (Nat.mul_le_mul (by decide : 168 ≤ 2^8)
    (Nat.pow_le_pow_left (show 4 ≤ 2^2 by decide) (1+k*(b+1))))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at h2
  apply Nat.le_trans h2
  apply Nat.pow_le_pow_right (by decide)
  change b ≤ K*e at hb
  have ht := Nat.mul_le_mul hk (show b+1 ≤ (K+1)*e by rw [Nat.add_mul,Nat.one_mul]; omega)
  change k*(b+1) ≤ K*e*((K+1)*e) at ht
  rw [show K*e*((K+1)*e) = K*(K+1)*e^2 by grind] at ht
  change e+3+(8+2*(1+k*(b+1))) ≤ (14+2*K*(K+1))*e^2
  rw [Nat.add_mul, Nat.mul_assoc 2 K, Nat.mul_assoc 2]
  have he := Nat.mul_le_mul_right e (show 1 ≤ e by omega)
  rw [Nat.one_mul,← Nat.pow_two] at he
  omega

/-- No formula-depth or edge-test assumption remains: a one-bit transition
    table suffices. The unresolved step is exhibiting this small table for
    the padded base *word*, not its conversion to a physical query. -/
theorem initial_decoder {a K k : Nat} (prog : Bits b → Branch (Hierarchy.s a) b)
    (hk : k ≤ K*(2*a+1)) (hb : b ≤ K*(2*a+1)) (start accept : Bits b) :
    ∃ W : List Op, W.length ≤ Hierarchy.budget (14+2*K*(K+1)) a ∧
      ∀ (t : Nat) (hn : Hierarchy.s a ≤ t+1) (x : Tape t) (z i j d : Bool),
        ∃ q : Bool, operate W (x,(z,i,j),d) = (x,(z ^^ q,i,j),d) ∧
          (q = true ↔ iter (move prog (front hn x)) (2^k) start = accept) := by
  obtain ⟨W,hw,hx⟩ := terminal_selector (edgeFn prog) (edgeFn_depth prog) (move prog)
    (edgeFn_ok prog) k start accept
  exact ⟨W,Nat.le_trans hw (exponent_bound hk hb),fun t hn x z i j d =>
    ⟨_, hx t hn x z i j d⟩⟩

#print axioms initial_decoder

#print axioms terminal_selector

#print axioms exchange_ok
#print axioms physical_query
#print axioms selector_word

#print axioms query_ok
#print axioms query_size
#print axioms reach_ok
#print axioms reach_depth
end ReturnFocus.Formula
