prelude
import Init.Data.Fin.Lemmas
import Init.Data.Nat.Lemmas
import Init.Omega

/-!
Clock layers for arbitrary state spaces and Boolean clocks.
Only Lean's core library is used. No initialized state. The program-level
and physical theorems derive bijectivity of the letters from the product.
The geometric compiler and the support bound are NOT assumed proved here.
-/
namespace ClockCycle

universe u v

def run {X : Type u} (f : X → X) : Nat → X → X
  | 0, x => x
  | k+1, x => f (run f k x)

variable {X : Type u} {Y : Type v}
variable {n s b : Nat} {f : X → X}

theorem run_add (f : X → X) (k l : Nat) (x : X) :
    run f (k+l) x = run f l (run f k x) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Nat.add_succ, run, ih]
    rfl

theorem commute (f : X → X) (k l : Nat) (x : X) :
    run f k (run f l x) = run f l (run f k x) := by
  rw [← run_add, Nat.add_comm, run_add]

/-- A full orbit of known length from every point.
The time-zero return is intentionally allowed in the divisibility statement. -/
structure Full (f : X → X) (n : Nat) : Prop where
  pos : 0 < n
  reaches : ∀ x y : X, ∃ k : Nat, run f k x = y
  returns : ∀ (x : X) (k : Nat), run f k x = x ↔ n ∣ k

theorem full_of_seed (f : X → X) (hn : 0 < n) (o : X)
    (onto : ∀ y : X, ∃ k : Nat, run f k o = y)
    (back : ∀ k : Nat, run f k o = o ↔ n ∣ k) : Full f n := by
  have toOrigin (x : X) : ∃ k : Nat, run f k x = o := by
    obtain ⟨j, hj⟩ := onto x
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j hn)
    refine ⟨k, ?_⟩
    rw [← hj, ← run_add, ← hk]
    exact (back _).mpr ⟨j, rfl⟩
  refine ⟨hn, ?_, ?_⟩
  · intro x y
    obtain ⟨k, hk⟩ := toOrigin x
    obtain ⟨l, hl⟩ := onto y
    exact ⟨k+l, by rw [run_add, hk, hl]⟩
  · intro x k
    constructor
    · intro h
      obtain ⟨j, hj⟩ := toOrigin x
      apply (back k).mp
      rw [← hj, commute, h]
    · intro h
      obtain ⟨j, hj⟩ := onto x
      rw [← hj, commute, (back k).mpr h]

theorem Full.bounded (h : Full f n) (x y : X) :
    ∃ k : Nat, k < n ∧ run f k x = y := by
  obtain ⟨j, hj⟩ := h.reaches x y
  refine ⟨j % n, Nat.mod_lt _ h.pos, ?_⟩
  have wrap := (h.returns x (n * (j / n))).mpr ⟨j / n, rfl⟩
  rw [← Nat.div_add_mod j n, run_add, wrap] at hj
  exact hj

theorem Full.first (h : Full f n) (x : X) :
    run f n x = x ∧ ∀ k : Nat, 0 < k → run f k x = x → n ≤ k := by
  exact ⟨(h.returns x n).mpr (Nat.dvd_refl _),
    fun k pos ret => Nat.le_of_dvd pos ((h.returns x k).mp ret)⟩

/-- The previous state is exactly n-1 steps ahead, including when n=1. -/
theorem Full.inverse (h : Full f n) :
    (∀ x, run f (n-1) (f x) = x) ∧ (∀ x, f (run f (n-1) x) = x) := by
  have right (x : X) : f (run f (n-1) x) = x := by
    have e : n-1+1 = n := Nat.sub_add_cancel h.pos
    change run f (n-1+1) x = x
    rw [e]
    exact (h.first x).1
  refine ⟨?_, right⟩
  intro x
  change run f (n-1) (run f 1 x) = x
  rw [commute]
  exact right x

def Bijective (f : X → X) : Prop :=
  (∀ ⦃x y⦄, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

theorem Full.bijective (h : Full f n) : Bijective f := by
  refine ⟨?_, fun y => ⟨run f (n-1) y, h.inverse.2 y⟩⟩
  intro x y eq
  exact (h.inverse.1 x).symm.trans ((congrArg (run f (n-1)) eq).trans (h.inverse.1 y))

/-- This proves uniqueness as well as existence of every visit before n. -/
theorem Full.once (h : Full f n) (x y : X) :
    ∃ k : Nat, k < n ∧ run f k x = y ∧
      ∀ j : Nat, j < n → run f j x = y → j = k := by
  have ltNo (u v : Nat) (uv : u < v) (vn : v < n)
      (a : run f u x = y) (b' : run f v x = y) : False := by
    have c : run f (v-u) y = y := by
      calc
        run f (v-u) y = run f (v-u) (run f u x) := by rw [a]
        _ = run f v x := by rw [← run_add, Nat.add_sub_of_le (Nat.le_of_lt uv)]
        _ = y := b'
    have le := (h.first y).2 (v-u) (by omega) c
    omega
  obtain ⟨k, hk, he⟩ := h.bounded x y
  refine ⟨k, hk, he, ?_⟩
  intro j hj e
  rcases Nat.lt_trichotomy j k with a | a | a
  · exact False.elim (ltNo j k a hk e he)
  · exact a
  · exact False.elim (ltNo k j a hj he e)

/-- Transfer across an arbitrary bijective relabeling. -/
theorem Full.relabel (h : Full f n) (enc : X → Y) (dec : Y → X)
    (left : ∀ x, dec (enc x) = x) (right : ∀ y, enc (dec y) = y) :
    Full (fun y => enc (f (dec y))) n := by
  have step (y : Y) (k : Nat) :
      run (fun y => enc (f (dec y))) k y = enc (run f k (dec y)) := by
    induction k with
    | zero => exact (right y).symm
    | succ k ih => rw [run, ih, left]; rfl
  refine ⟨h.pos, ?_, ?_⟩
  · intro y z
    obtain ⟨k, hk⟩ := h.reaches (dec y) (dec z)
    exact ⟨k, by rw [step, hk, right]⟩
  · intro y k
    rw [step]
    constructor
    · intro he
      apply (h.returns (dec y) k).mp
      exact (left _).symm.trans (congrArg dec he)
    · intro hd
      rw [(h.returns (dec y) k).mpr hd, right]

/-! Phase index, chronological program product, and first return. -/

def address (hs : 0 < s) (i : Nat) : Fin s := ⟨i % s, Nat.mod_lt _ hs⟩

theorem address_val (hs : 0 < s) (i : Fin s) : address hs i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem address_zero (hs : 0 < s) (k : Nat) :
    address hs k = address hs 0 ↔ s ∣ k := by
  constructor
  · intro e
    have eq : k % s = 0 % s := congrArg Fin.val e
    exact Nat.dvd_of_mod_eq_zero (eq.trans (Nat.zero_mod s))
  · intro hd
    exact Fin.ext ((Nat.mod_eq_zero_of_dvd hd).trans (Nat.zero_mod s).symm)

def tick (hs : 0 < s) (i : Fin s) := address hs (i.val + 1)

theorem tick_at (hs : 0 < s) (k : Nat) :
    tick hs (address hs k) = address hs (k+1) :=
  Fin.ext (Nat.mod_add_mod k s 1)

theorem tick_run (hs : 0 < s) (k : Nat) :
    run (tick hs) k (address hs 0) = address hs k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih, tick_at]

theorem tick_full (hs : 0 < s) : Full (tick hs) s := by
  apply full_of_seed _ hs (address hs 0)
  · intro i
    exact ⟨i.val, (tick_run hs i.val).trans (address_val hs i)⟩
  · intro k
    rw [tick_run, address_zero]

def step (hs : 0 < s) (G : Fin s → X → X) (z : Fin s × X) : Fin s × X :=
  (tick hs z.1, G z.1 z.2)

/-- Apply letters 0, 1, ..., k-1 in that order, wrapping at s. -/
def initial (hs : 0 < s) (G : Fin s → X → X) : Nat → X → X
  | 0, x => x
  | k+1, x => G (address hs k) (initial hs G k x)

def product (hs : 0 < s) (G : Fin s → X → X) := initial hs G s

theorem trace (hs : 0 < s) (G : Fin s → X → X) (k : Nat) (x : X) :
    run (step hs G) k (address hs 0, x) = (address hs k, initial hs G k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, ih]
    change (tick hs (address hs k), _) = _
    rw [tick_at]
    rfl

theorem phase_return (hs : 0 < s) (G : Fin s → X → X) (k : Nat) (x : X) :
    (run (step hs G) k (address hs 0, x)).1 = address hs 0 ↔ s ∣ k := by
  rw [trace]
  exact address_zero hs k

theorem first_lap (hs : 0 < s) (G : Fin s → X → X) (x : X) :
    run (step hs G) s (address hs 0, x) = (address hs 0, product hs G x) ∧
    ∀ k, 0 < k → (run (step hs G) k (address hs 0, x)).1 = address hs 0 → s ≤ k := by
  refine ⟨?_, fun k hk he => Nat.le_of_dvd hk ((phase_return hs G k x).mp he)⟩
  rw [trace, (address_zero hs s).mpr (Nat.dvd_refl s)]
  rfl

theorem laps (hs : 0 < s) (G : Fin s → X → X) (k : Nat) (x : X) :
    run (step hs G) (s*k) (address hs 0, x) =
      (address hs 0, run (product hs G) k x) := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [Nat.mul_succ, run_add, ih, (first_lap hs G _).1]
    rfl

theorem initial_onto (hs : 0 < s) (G : Fin s → X → X)
    (hg : ∀ i y, ∃ x, G i x = y) (k : Nat) (y : X) :
    ∃ x, initial hs G k x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, rfl⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := hg (address hs k) y
    obtain ⟨x, hx⟩ := ih v
    exact ⟨x, by rw [initial, hx, hv]⟩

theorem step_full (hs : 0 < s) (G : Fin s → X → X)
    (hg : ∀ i y, ∃ x, G i x = y) (h : Full (product hs G) b) (o : X) :
    Full (step hs G) (s*b) := by
  apply full_of_seed _ (Nat.mul_pos hs h.pos) (address hs 0, o)
  · rintro ⟨i, y⟩
    obtain ⟨v, hv⟩ := initial_onto hs G hg i.val y
    obtain ⟨k, hk⟩ := h.reaches o v
    exact ⟨s*k + i.val, by rw [run_add, laps, hk, trace, address_val, hv]⟩
  · intro k
    constructor
    · intro eq
      have e := (phase_return hs G k o).mp (congrArg Prod.fst eq)
      obtain ⟨l, rfl⟩ := e
      rw [laps] at eq
      have hz := (h.returns o l).mp (congrArg Prod.snd eq)
      obtain ⟨q, rfl⟩ := hz
      exact ⟨q, (Nat.mul_assoc s b q).symm⟩
    · rintro ⟨q, rfl⟩
      rw [Nat.mul_assoc, laps, (h.returns o (b*q)).mpr ⟨q, rfl⟩]

/-! Physical bit representation: the phase is in the s low bits. -/

abbrev State (n : Nat) := Fin n → Bool

def value : (n : Nat) → State n → Nat
  | 0, _ => 0
  | n+1, x => 2 * value n (fun i => x i.succ) + (if x 0 then 1 else 0)

def bits : (n : Nat) → Nat → State n
  | 0, _ => fun i => Fin.elim0 i
  | n+1, k => Fin.cases (motive := fun _ => Bool)
      (decide (k % 2 = 1)) (bits n (k / 2))

theorem value_lt (n : Nat) (x : State n) : value n x < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := ih (fun i => x i.succ)
    rw [value, Nat.pow_succ]
    split <;> omega

theorem value_bits (n : Nat) (k : Nat) (hk : k < 2^n) :
    value n (bits n k) = k := by
  induction n generalizing k with
  | zero =>
    rw [Nat.pow_zero] at hk
    rw [value]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hk
    have div : k/2 < 2^n := by omega
    rw [value, bits]
    simp only [Fin.cases_succ, Fin.cases_zero, ih _ div, decide_eq_true_eq]
    split <;> omega

theorem bits_value (n : Nat) (x : State n) : bits n (value n x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    let t : State n := fun i => x i.succ
    have lo : decide (value (n+1) x % 2 = 1) = x 0 := by
      rw [value]
      cases x 0 <;> simp <;> omega
    have hi : value (n+1) x / 2 = value n t := by
      rw [value]; unfold t; split <;> omega
    funext i
    rw [bits, lo, hi, ih]
    cases i using Fin.cases with
    | zero => rw [Fin.cases_zero]
    | succ j => rw [Fin.cases_succ]

def num (x : State n) : Fin (2^n) := ⟨value n x, value_lt n x⟩
def binary (j : Fin (2^n)) : State n := bits n j.val

theorem num_binary (j : Fin (2^n)) : num (binary j) = j :=
  Fin.ext (value_bits n j.val j.isLt)

theorem binary_num (x : State n) : binary (num x) = x := bits_value n x

def increment (n : Nat) (x : State n) : State n :=
  binary (tick (Nat.two_pow_pos n) (num x))

theorem increment_full (n : Nat) : Full (increment n) (2^n) :=
  (tick_full (Nat.two_pow_pos n)).relabel binary num num_binary binary_num

def pack (z : Fin (2^s) × State b) : State (s+b) :=
  Fin.addCases (motive := fun _ => Bool) (binary z.1) z.2

def unpack (x : State (s+b)) : Fin (2^s) × State b :=
  (num (n := s) (fun i => x (i.castAdd b)), fun j => x (j.natAdd s))

theorem unpack_pack (z : Fin (2^s) × State b) : unpack (pack z) = z := by
  unfold unpack pack
  simp only [Fin.addCases_left, Fin.addCases_right, num_binary]

theorem pack_unpack (x : State (s+b)) : pack (unpack (s:=s) (b:=b) x) = x := by
  funext i
  unfold pack unpack
  simp only [binary_num]
  cases i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]

/-- A program includes identity padding where desired. -/
abbrev Program (s b : Nat) := Fin (2^s) → State b → State b

def eval (P : Program s b) : State b → State b := product (Nat.two_pow_pos s) P

def net (P : Program s b) (x : State (s+b)) : State (s+b) :=
  pack (step (Nat.two_pow_pos s) P (unpack x))

def Good (P : Program s b) := Full (eval P) (2^b)

def Letters (P : Program s b) := ∀ i, Bijective (P i)

/-- The Q produced by a compiler has this pointwise obligation on all bits. -/
def Implements {t : Nat} (P : Program s b) (Q : Program t (s+b)) :=
  ∀ x, eval Q x = net P x


theorem physical_trace (P : Program s b) (k : Nat) (z : Fin (2^s) × State b) :
    run (net P) k (pack z) = pack (run (step (Nat.two_pow_pos s) P) k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, ih, net, unpack_pack]
    rfl

/-- Exact first return on the physical wires. Clock zero is a section used
in this proof, not an initialization requirement. -/
theorem physical_lap (P : Program s b) (y : State b) :
    let z := address (Nat.two_pow_pos s) 0
    run (net P) (2^s) (pack (z,y)) = pack (z,eval P y) ∧
    ∀ k, (unpack (s:=s) (b:=b) (run (net P) k (pack (z,y)))).1 = z ↔ 2^s ∣ k := by
  dsimp only
  constructor
  · rw [physical_trace, (first_lap _ _ _).1]
    rfl
  · intro k
    rw [physical_trace, unpack_pack]
    exact phase_return _ _ _ _


/-! There is no need to assume the letters are permutations:
the product is bijective and the data cube is finite. -/

private def swap (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swap_twice (a b x : Fin n) : swap a b (swap a b x) = x := by
  by_cases h : x = a
  · subst x
    by_cases q : b = a
    · subst b; simp [swap]
    · simp [swap, q]
  · by_cases q : x = b
    · subst x; simp [swap, h]
    · simp [swap, h, q]

private theorem onto_fin (n : Nat) (g : Fin n → Fin n)
    (inj : ∀ ⦃x y⦄, g x = g y → x = y) : ∀ y, ∃ x, g x = y := by
  induction n with
  | zero => intro y; exact Fin.elim0 y
  | succ n ih =>
    let t := swap (g 0) 0
    have tt (x) : t (t x) = x := swap_twice _ _ _
    let u := fun i => t (g i)
    have u0 : u 0 = 0 := by simp [u, t, swap]
    have ui ⦃x y⦄ (eq : u x = u y) : x = y := by
      apply inj
      exact (tt (g x)).symm.trans ((congrArg t eq).trans (tt (g y)))
    have nz (i : Fin n) : u i.succ ≠ 0 :=
      fun e => Fin.succ_ne_zero i (ui (e.trans u0.symm))
    let v := fun i : Fin n => (u i.succ).pred (nz i)
    have vs (i : Fin n) : (v i).succ = u i.succ := Fin.succ_pred _ _
    have vi ⦃x y⦄ (eq : v x = v y) : x = y := by
      apply Fin.succ_inj.mp
      apply ui
      rw [← vs, ← vs, eq]
    have su (y : Fin (n+1)) : ∃ x, u x = y := by
      cases y using Fin.cases with
      | zero => exact ⟨0, u0⟩
      | succ j =>
        obtain ⟨i, hi⟩ := ih v vi j
        exact ⟨i.succ, by rw [← vs, hi]⟩
    intro y
    obtain ⟨x, hx⟩ := su (t y)
    exact ⟨x, (tt (g x)).symm.trans ((congrArg t hx).trans (tt y))⟩

private theorem onto_state (g : State b → State b)
    (inj : ∀ ⦃x y⦄, g x = g y → x = y) : ∀ y, ∃ x, g x = y := by
  let f := fun i : Fin (2^b) => num (g (binary i))
  have cancel ⦃x y : State b⦄ (eq : num x = num y) : x = y :=
    (binary_num x).symm.trans ((congrArg binary eq).trans (binary_num y))
  have fi ⦃i j⦄ (eq : f i = f j) : i = j := by
    have e : binary i = binary j := inj (cancel eq)
    exact (num_binary i).symm.trans ((congrArg num e).trans (num_binary j))
  intro y
  obtain ⟨i, hi⟩ := onto_fin _ f fi (num y)
  exact ⟨binary i, cancel hi⟩

theorem Good.letters {P : Program s b} (hp : Good P) : Letters P := by
  let a := initial (Nat.two_pow_pos s) P
  have inj (k : Nat) (hk : k ≤ 2^s) ⦃x y⦄ (e : a k x = a k y) : x = y := by
    have lift (j : Nat) (hj : k ≤ j) : a j x = a j y := by
      induction hj with
      | refl => exact e
      | step _ ih =>
        unfold a at *
        rw [initial, initial, ih]
    exact (Full.bijective hp).1 (lift _ hk)
  intro i
  have next (x) : a (i.val+1) x = P i (a i.val x) := by
    unfold a
    rw [initial, address_val]
  have pi ⦃x y⦄ (e : P i x = P i y) : x = y := by
    obtain ⟨x', hx⟩ := onto_state _ (inj i.val (Nat.le_of_lt i.isLt)) x
    obtain ⟨y', hy⟩ := onto_state _ (inj i.val (Nat.le_of_lt i.isLt)) y
    have E : a (i.val+1) x' = a (i.val+1) y' := by rw [next, next, hx, hy, e]
    have E' := inj _ i.isLt E
    exact hx.symm.trans ((congrArg (a i.val) E').trans hy)
  exact ⟨pi, onto_state _ pi⟩

theorem net_full (P : Program s b) (hp : Good P) :
    Full (net P) (2^(s+b)) := by
  rw [Nat.pow_add]
  have h := step_full (Nat.two_pow_pos s) P (fun i => (hp.letters i).2)
    hp (fun _ => false)
  exact h.relabel pack unpack unpack_pack pack_unpack

theorem compile_good {t : Nat} (P : Program s b) (Q : Program t (s+b))
    (hp : Good P) (hq : Implements P Q) :
    Good Q := by
  unfold Good
  rw [show eval Q = net P from funext hq]
  exact net_full P hp

/-- A certificate for an arbitrary number of clock layers. The base word
may compute a conjugate, not necessarily the original increment. -/
inductive Tower : {s b : Nat} → Program s b → Prop
  | base {s b : Nat} (P : Program s b)
      (enc dec : State b → State b) (h1 : ∀ x, dec (enc x) = x)
      (h2 : ∀ x, enc (dec x) = x)
      (correct : ∀ y, eval P y = enc (increment b (dec y))) : Tower P
  | more {s b t : Nat} (P : Program s b) (Q : Program t (s+b))
      (prev : Tower P) (correct : Implements P Q) : Tower Q

theorem Tower.good {P : Program s b} (h : Tower P) : Good P := by
  induction h with
  | base P enc dec h1 h2 correct =>
    unfold Good
    rw [show eval P = _ from funext correct]
    exact (increment_full _).relabel enc dec h1 h2
  | more P Q _ correct ih =>
    exact compile_good P Q ih correct

theorem final_cycle {P : Program s b} (h : Tower P) :
    Bijective (net P) ∧
    (∀ x k, run (net P) k x = x ↔ 2^(s+b) ∣ k) ∧
    (∀ x, run (net P) (2^(s+b)) x = x ∧
      ∀ k, 0 < k → run (net P) k x = x → 2^(s+b) ≤ k) ∧
    (∀ x y, ∃ k : Nat, k < 2^(s+b) ∧ run (net P) k x = y ∧
      ∀ j : Nat, j < 2^(s+b) → run (net P) j x = y → j = k) := by
  have a := net_full P h.good
  exact ⟨a.bijective, a.returns, a.first, a.once⟩

/-- Interface to the formal question's orbit predicate. In the project
take powAct k x := (F ^ k) x. Its zero and successor equations are the
usual identity and left composition by the permutation F. -/
theorem formal_orbit {P : Program s b} (h : Tower P)
    (powAct : Nat → State (s+b) → State (s+b))
    (zero : ∀ x, powAct 0 x = x)
    (succ : ∀ k x, powAct (k+1) x = net P (powAct k x)) :
    ∃ x₀ : State (s+b), ∀ y : State (s+b), ∃ k : Nat, powAct k x₀ = y := by
  have law (k : Nat) (x : State (s+b)) : powAct k x = run (net P) k x := by
    induction k with
    | zero => exact zero x
    | succ k ih => rw [succ, ih]; rfl
  let x₀ : State (s+b) := fun _ => false
  refine ⟨x₀, ?_⟩
  intro y
  obtain ⟨k, hk⟩ := (net_full P h.good).reaches x₀ y
  exact ⟨k, (law k x₀).trans hk⟩

#check ClockCycle.compile_good
#check ClockCycle.final_cycle
#check ClockCycle.formal_orbit
#print axioms ClockCycle.increment_full
#print axioms ClockCycle.first_lap
#print axioms ClockCycle.step_full
#print axioms ClockCycle.physical_lap
#print axioms ClockCycle.Good.letters
#print axioms ClockCycle.net_full
#print axioms ClockCycle.compile_good
#print axioms ClockCycle.Tower.good
#print axioms ClockCycle.final_cycle
#print axioms ClockCycle.formal_orbit
end ClockCycle
