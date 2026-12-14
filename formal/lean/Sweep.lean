import Ring
import Wiring

/-!
One clock-extension step on the ring coordinates.  All taps are inputs;
the temporary masks in the mathematics are functions, not storage.
Commands are interpreted at the level of parallel residue-class gates.
-/

namespace ReturnFocus.Sweep
open ReturnFocus.Wiring
open ReturnFocus.Ring

abbrev Site (p : Nat) := Fin (3^p)
abbrev Data (p : Nat) := Site p → Option T
abbrev Mask (p : Nat) := Site p → Bool
abbrev Clock := Nat → Bool

variable {p a j n : Nat}

def shift (i : Site p) (d : Nat) : Site p :=
  ⟨(i.val+d) % 3^p, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

@[simp] theorem shift_zero (i : Site p) : shift i 0 = i := by
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem shift_add (i : Site p) (d h : Nat) :
    shift (shift i d) h = shift i (d+h) := by
  apply Fin.ext
  simp only [shift,Nat.mod_add_mod,Nat.add_assoc]

@[simp] theorem shift_wrap (i : Site p) : shift i (3^p) = i := by
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt i.isLt]

def cell (w : Mask p) (u : Data p) (i : Site p) : Cell := ⟨w i, u i⟩

/-- Synchronous update. The right-hand side reads the original data. -/
def sync (w : Mask p) (u : Data p) : Data p := fun i =>
  (push (cell w u i) (val (cell w u (shift i 1)))).sym

theorem sync_cell (w : Mask p) (u : Data p) (i : Site p) :
    cell w (sync w u) i = push (cell w u i) (val (cell w u (shift i 1))) := by
  unfold cell sync
  simp only [cell]
  generalize he : push _ _ = c
  have ht := push_tap (cell w u i) (val (cell w u (shift i 1)))
  unfold cell at ht
  rw [he] at ht
  change c.tap = w i at ht
  rw [← ht]

/-! Exact comparison to the list semantics of Ring.R, including wraparound. -/
def block (w : Mask p) (u : Data p) : Nat → Site p → List Cell
  | 0, _ => []
  | n+1, i => cell w u i :: block w u n (shift i 1)

theorem block_first (w : Mask p) (u : Data p) (n : Nat) (i : Site p) :
    first (val (cell w u (shift i n))) (block w u n i) = val (cell w u i) := by
  cases n <;> simp [block,first]

theorem block_sync (w : Mask p) (u : Data p) (n : Nat) (i : Site p) :
    block w (sync w u) n i = sweep (val (cell w u (shift i n))) (block w u n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [block,block,sweep, sync_cell,ih,
        show shift i (n+1) = shift (shift i 1) n by rw [shift_add, Nat.add_comm],
        block_first]

def anchor (w : Mask p) (u : Data p) (i : Site p) : State :=
  (block w u (3^p-1) (shift i 1), cell w u i)

theorem anchor_sync (w : Mask p) (u : Data p) (i : Site p) :
    anchor w (sync w u) i = R (anchor w u i) := by
  have ht : shift (shift i 1) (3^p - 1) = i := by
    have h : 0 < 3^p := Nat.pow_pos (by decide)
    rw [shift_add, show 1+(3^p-1) = 3^p by omega, shift_wrap]
  have hb := block_first w u (3^p-1) (shift i 1)
  rw [ht] at hb
  simp only [anchor,R,block_sync,sync_cell,ht,hb]

theorem block_ext {w : Mask p} {u v : Data p} {i : Site p} (n : Nat)
    (he : block w u n i = block w v n i) :
    ∀ d < n, u (shift i d) = v (shift i d) := by
  induction n generalizing i with
  | zero => intro _ h; omega
  | succ n ih =>
    rw [block,block,List.cons.injEq] at he
    rintro (_|d) hd
    · simp only [shift_zero]
      exact congrArg Cell.sym he.1
    · have h := ih he.2 d (by omega)
      rw [shift_add, Nat.add_comm] at h
      exact h

def origin (p : Nat) : Site p := ⟨0, Nat.pow_pos (by decide)⟩

theorem anchor_inj (w : Mask p) : Function.Injective (fun u => anchor w u (origin p)) := by
  intro u v h
  funext i
  simp only [anchor,Prod.mk.injEq] at h
  rcases i with ⟨_|d,hd⟩
  · exact congrArg Cell.sym h.2
  · have e := block_ext _ h.1 d (by omega)
    rw [shift_add,show shift (origin p) (1+d) = ⟨d+1,hd⟩ by
        apply Fin.ext
        simp [shift,origin,Nat.add_comm 1 d,Nat.mod_eq_of_lt hd]] at e
    exact e

theorem block_length (w : Mask p) (u : Data p) (n : Nat) (i : Site p) :
    (block w u n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [block,ih]

theorem sync_inj (w : Mask p) : Function.Injective (sync w) := by
  have dec (u : Data p) : invR (anchor w (sync w u) (origin p)) = anchor w u (origin p) := by
    rw [anchor_sync]
    apply left_inverse
    apply width_power (p:=p)
    simp only [anchor,block_length]
    have h : 0 < 3^p := Nat.pow_pos (by decide)
    omega
  intro u v e
  apply anchor_inj w
  change anchor w u (origin p) = anchor w v (origin p)
  rw [← dec u,← dec v,e]

/-! Fresh taps, without hypotheses on the other coordinates. -/
def phase (a : Nat) (i : Site p) := i.val % period a

theorem period_pos (a : Nat) : 0 < period a := Nat.pow_pos (by decide)

theorem phase_lt (a : Nat) (i : Site p) : phase a i < period a :=
  Nat.mod_lt _ (period_pos a)

theorem phase_shift (hp : 2*a+5 ≤ p) (i : Site p) (d : Nat) :
    phase a (shift i d) = (phase a i + d) % period a := by
  unfold phase shift
  simp only [Nat.mod_mod_of_dvd _ (show period a ∣ 3^p from Nat.pow_dvd_pow 3 hp),
             Nat.mod_add_mod]

theorem belongs {i : Site p} (h : phase a i = start a j) : Tap i.val a j := by
  refine ⟨i.val / period a,?_⟩
  rw [← h]
  exact (Nat.mod_add_div _ _).symm

theorem unique_here {i : Site p} {k : Nat} (hj : j < width a) (hk : k < width a)
    (h : phase a i = start a j) (g : phase a i = start a k) : j = k :=
  (unique_tap hj hk (belongs h) (belongs g)).2

def Fresh (a : Nat) (v : Mask p) : Prop :=
  ∀ i j, j < width a → phase a i = start a j → v i = true

/-- The old mask may contain arbitrary additional taps at other exponents,
    and arbitrary old conditions on sites not divisible by three. -/
theorem fresh_of_layout (ha : 0 < a) (v : Mask p)
    (hv : ∀ i, v i = false → ¬ 3 ∣ i.val ∨
         ∃ b k, b ≠ a ∧ k < width b ∧ Tap i.val b k) : Fresh a v := by
  intro i j hj h
  cases he : v i with
  | true => rfl
  | false =>
    rcases hv i he with h' | ⟨b,k,hn,hk,ht⟩
    · exact (h' (not_reserved ha (belongs h))).elim
    · exact (hn (unique_tap hk hj ht (belongs h)).1).elim

def install (a : Nat) (v : Mask p) (x : Clock) : Nat → Mask p
  | 0 => v
  | k+1 => fun i =>
      if phase a i = start a k then !(x k) else install a v x k i

def newMask (a : Nat) (v : Mask p) (x : Clock) := install a v x (width a)

theorem install_at (v : Mask p) (x : Clock) (i : Site p) (hj : j < n)
    (hn : n ≤ width a) (h : phase a i = start a j) :
    install a v x n i = !(x j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [install]
    split
    next he => rw [unique_here (by omega) (by omega) h he]
    next he =>
      have hne : j ≠ n := fun e => he (e ▸ h)
      exact ih (by omega) (by omega)

theorem installed (v : Mask p) (x : Clock) (i : Site p)
    (hj : j < width a) (h : phase a i = start a j) :
    newMask a v x i = !(x j) := install_at v x i hj (Nat.le_refl _) h

theorem untouched (v : Mask p) (x : Clock) (i : Site p)
    (h : ∀ k < n, phase a i ≠ start a k) : install a v x n i = v i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [install,h n (by omega),↓reduceIte]
    exact ih (fun k hk => h k (by omega))

/-- Distance, in the positive cyclic direction, to the next member of P_b.
    We use this representative only when reading the *new* mask sites. -/
def gap (L b r : Nat) := if r ≤ b then b-r else L+b-r

theorem gap_spec {L b r : Nat} (hb : b < L) (hr : r < L) :
    gap L b r < L ∧ (r + gap L b r) % L = b := by
  unfold gap
  split
  · exact ⟨by omega,by rw [show r+(b-r) = b by omega,Nat.mod_eq_of_lt hb]⟩
  · exact ⟨by omega,by rw [show r+(L+b-r) = b+L by omega,
                              Nat.add_mod_right,Nat.mod_eq_of_lt hb]⟩

theorem gap_unique {L b r d : Nat} (hr : r < L) (hd : d < L)
    (h : (r + d) % L = b) : gap L b r = d := by
  unfold gap
  by_cases hlt : r+d < L
  · rw [Nat.mod_eq_of_lt hlt] at h
    rw [ite_eq_left (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
    rw [ite_eq_right (by omega)]
    omega

def distance (a j : Nat) (i : Site p) := gap (period a) (start a j) (phase a i)

theorem dist_lt (hj : j < width a) (i : Site p) : distance a j i < period a :=
  (gap_spec (start_lt hj) (phase_lt a i)).1

theorem reach (hp : 2*a+5 ≤ p) (hj : j < width a) (i : Site p) :
    phase a (shift i (distance a j i)) = start a j := by
  rw [phase_shift hp]
  exact (gap_spec (start_lt hj) (phase_lt a i)).2

theorem dist_zero (hp : 2*a+5 ≤ p) (hj : j < width a)
    (i : Site p) (h : distance a j i = 0) : phase a i = start a j := by
  have hr := reach hp hj i
  rw [h,shift_zero] at hr
  exact hr

/-- The restored neighbor is exactly one layer closer to a selected cut. -/
theorem next_layer (hp : 2*a+5 ≤ p) (hj : j < width a) (i : Site p)
    (h : distance a j i = n+1) : distance a j (shift i 1) = n := by
  have hr := reach hp hj i
  rw [h,show n+1 = 1+n by omega,← shift_add,phase_shift hp] at hr
  have hl := dist_lt hj i
  exact gap_unique (phase_lt _ _) (by omega) hr

/-- A layer addresses one fixed residue class.  In this class all the
    offsets used for reading new clock bits are the same. -/
theorem layer_class (hj : j < width a) (i : Site p) (hn : n < period a) :
    distance a j i = n ↔ phase a i = gap (period a) (start a j) n := by
  constructor
  · intro h
    have he := (gap_spec (start_lt hj) (phase_lt a i)).2
    rw [← show distance a j i = gap (period a) (start a j) (phase a i) from rfl,
        h,Nat.add_comm] at he
    exact (gap_unique hn (phase_lt a i) he).symm
  · intro h
    apply gap_unique (phase_lt a i) hn
    rw [h,Nat.add_comm]
    exact (gap_spec (start_lt hj) hn).2

/-- Distinct starting cells of a layer have disjoint triples. -/
theorem triples_disjoint (hp : 2*a+5 ≤ p) {i k : Site p}
    (hi : phase a i = phase a k) {b c : Nat} (hb : b < 3) (hc : c < 3)
    (h : shift i b = shift k c) : i = k ∧ b = c := by
  have hl : 3 ≤ period a := by
    change 3^1 ≤ 3^(2*a+5)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he := congrArg (phase a) h
  rw [phase_shift hp,phase_shift hp,hi] at he
  have hd := gap_unique (phase_lt a k) (Nat.lt_of_lt_of_le hb hl) he
  have he' := gap_unique (phase_lt a k) (Nat.lt_of_lt_of_le hc hl)
    (rfl : (phase a k+c) % period a = _)
  have eq : b = c := hd.symm.trans he'
  subst c
  refine ⟨?_,rfl⟩
  have hm : 3 ≤ 3^p :=
    Nat.le_trans hl (Nat.pow_le_pow_right (by decide) hp)
  have hh := congrArg (fun f : Site p => shift f (3^p-b)) h
  simp only [shift_add,show b+(3^p-b) = 3^p by omega,shift_wrap] at hh
  exact hh

/-! The actual guards read only bounded-offset values of the installed mask. -/
def sample (a j : Nat) (w : Mask p) (i : Site p) :=
  w (shift i (distance a j i))

def prefixOn (a : Nat) (w : Mask p) (i : Site p) : Nat → Bool
  | 0 => true
  | k+1 => prefixOn a w i k && sample a k w i

def gate (a j : Nat) (w : Mask p) (i : Site p) :=
  prefixOn a w i j && !(sample a j w i)

def zero (x : Clock) : Nat → Bool
  | 0 => true
  | k+1 => zero x k && !(x k)

theorem zero_iff (x : Clock) (n : Nat) : zero x n = true ↔ ∀ k < n, x k = false := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [zero,Bool.and_eq_true,ih,Bool.not_eq_true']
    constructor
    · rintro ⟨h₁,h₂⟩ k hk
      by_cases e : k = n
      · rw [e,h₂]
      · exact h₁ k (by omega)
    · intro h
      exact ⟨fun k hk => h k (by omega),h n (by omega)⟩

theorem sample_eq (hp : 2*a+5 ≤ p) (hj : j < width a)
    (v : Mask p) (x : Clock) (i : Site p) :
    sample a j (newMask a v x) i = !(x j) :=
  installed v x _ hj (reach hp hj i)

theorem prefix_eq (hp : 2*a+5 ≤ p) (hn : n ≤ width a)
    (v : Mask p) (x : Clock) (i : Site p) :
    prefixOn a (newMask a v x) i n = zero x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixOn,ih (by omega),sample_eq hp (by omega),zero]

/-- Every cell tests exactly the same least-one condition from its own
    nearby representatives.  No global flag is used. -/
theorem gate_eq (hp : 2*a+5 ≤ p) (hj : j < width a)
    (v : Mask p) (x : Clock) (i : Site p) :
    gate a j (newMask a v x) i = (zero x j && x j) := by
  unfold gate
  rw [prefix_eq hp (by omega), sample_eq hp hj,Bool.not_not]

theorem first_iff (hp : 2*a+5 ≤ p) (hj : j < width a)
    (v : Mask p) (x : Clock) (i : Site p) :
    gate a j (newMask a v x) i = true ↔ (∀ k < j, x k = false) ∧ x j = true := by
  rw [gate_eq hp hj,Bool.and_eq_true,zero_iff]

theorem zero_installs (hv : Fresh a v) (x : Clock) (hx : zero x (width a) = true) :
    newMask a v x = v := by
  funext i
  by_cases h : ∃ j < width a, phase a i = start a j
  · obtain ⟨j,hj,he⟩ := h
    rw [installed v x i hj he,(zero_iff x _).mp hx j hj,hv i j hj he]
    rfl
  · exact untouched v x i (fun k hk he => h ⟨k,hk,he⟩)

/-- One fixed residue-class layer; the target-local tap is handled by pull.
    It is not replaced by a periodic representative. -/
def layer (a j n : Nat) (w : Mask p) (u : Data p) : Data p := fun i =>
  if distance a j i = n ∧ gate a j w i = true then
    (pull (cell w u i) (val (cell w u (shift i 1)))).sym
  else u i

/-- Chronological layers d=1,...,n, i.e. k=L-1,...,L-n. -/
def scan (a j : Nat) (w : Mask p) (u : Data p) : Nat → Data p
  | 0 => u
  | n+1 => layer a j (n+1) w (scan a j w u n)

theorem scan_off (w : Mask p) (u : Data p) (n : Nat)
    (h : ∀ i, gate a j w i = false) : scan a j w u n = u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,ih]
    funext i
    simp [layer,h]

/-- Exact recovery invariant. Cells at the cuts or already reached by the
    decreasing sweep are restored, and every other cell is still synchronous.
    This theorem only needs cuts in the selected class, no periodicity of w. -/
theorem scan_progress (hp : 2*a+5 ≤ p) (hj : j < width a)
    (w : Mask p) (u : Data p)
    (hg : ∀ i, gate a j w i = true)
    (hc : ∀ i, phase a i = start a j → w i = false) (n : Nat) (i : Site p) :
    scan a j w (sync w u) n i =
      if distance a j i ≤ n then u i else sync w u i := by
  induction n generalizing i with
  | zero =>
    rw [scan]
    split
    next h =>
      have hd := dist_zero hp hj i (by omega)
      simp [sync,push,cell,hc i hd]
    next => rfl
  | succ n ih =>
    rw [scan]
    unfold layer
    by_cases he : distance a j i = n+1
    · have hn := next_layer hp hj i he
      simp only [he,hg,and_self,↓reduceIte,Nat.le_refl]
      have hi := ih i
      have hu := ih (shift i 1)
      simp only [he,Nat.not_succ_le_self,↓reduceIte] at hi
      simp only [hn,Nat.le_refl,↓reduceIte] at hu
      have cell_i : cell w (scan a j w (sync w u) n) i = cell w (sync w u) i := by
        unfold cell
        rw [hi]
      have cell_n : cell w (scan a j w (sync w u) n) (shift i 1) = cell w u (shift i 1) := by
        unfold cell
        rw [hu]
      rw [cell_i,cell_n,sync_cell,pull_push]
      rfl
    · have hiff : (distance a j i ≤ n+1) = (distance a j i ≤ n) := propext (by omega)
      simp only [he,false_and,↓reduceIte,hiff]
      exact ih i

theorem scan_on (hp : 2*a+5 ≤ p) (hj : j < width a)
    (w : Mask p) (u : Data p)
    (hg : ∀ i, gate a j w i = true)
    (hc : ∀ i, phase a i = start a j → w i = false) :
    scan a j w (sync w u) (period a - 1) = u := by
  funext i
  rw [scan_progress hp hj w u hg hc]
  have hd := dist_lt hj i
  exact ite_eq_left (by omega)

/-- Concatenate one whole guarded scan per clock bit, without deciding at
    compile time which bit (if any) is the first one. -/
def repairs (a : Nat) (w : Mask p) (u : Data p) : Nat → Data p
  | 0 => u
  | j+1 => scan a j w (repairs a w u j) (period a-1)

theorem repairs_ok (hp : 2*a+5 ≤ p) (hn : n ≤ width a)
    (v : Mask p) (x : Clock) (u : Data p) :
    let w := newMask a v x
    repairs a w (sync w u) n = if zero x n then sync w u else u := by
  let w := newMask a v x
  change repairs a w (sync w u) n = if zero x n then sync w u else u
  induction n with
  | zero => rfl
  | succ j ih =>
    have hj : j < width a := hn
    have g (i : Site p) : gate a j w i = (zero x j && x j) := gate_eq hp hj v x i
    rw [repairs,ih (by omega),zero]
    cases hz : zero x j with
    | false =>
      have h (i : Site p) : gate a j w i = false := by rw [g,hz]; rfl
      exact scan_off w u _ h
    | true =>
      cases hx : x j with
      | false =>
        have h (i : Site p) : gate a j w i = false := by rw [g,hx,hz]; rfl
        exact scan_off w (sync w u) _ h
      | true =>
        have h (i : Site p) : gate a j w i = true := by rw [g,hz,hx]; rfl
        have cut (i : Site p) (he : phase a i = start a j) : w i = false := by
          change newMask a v x i = false
          rw [installed v x i hj he,hx]
          rfl
        exact scan_on hp hj w u h cut

/-- One special letter with the new wiring, then only the parallel layers.
    The masks and the clock are immutable during this word. -/
def compiledRing (a : Nat) (v : Mask p) (x : Clock) (u : Data p) :=
  let w := newMask a v x
  repairs a w (sync w u) (width a)

theorem ring_step (hp : 2*a+5 ≤ p) (v : Mask p) (hv : Fresh a v)
    (x : Clock) (u : Data p) :
    compiledRing a v x u = if zero x (width a) then sync v u else u := by
  unfold compiledRing
  rw [repairs_ok hp (Nat.le_refl _)]
  cases hx : zero x (width a) with
  | false => rfl
  | true => rw [zero_installs hv x hx]

theorem ring_step_list (hp : 2*a+5 ≤ p) (v : Mask p) (hv : Fresh a v)
    (x : Clock) (u : Data p) (i : Site p) :
    anchor v (compiledRing a v x u) i =
      if zero x (width a) then R (anchor v u i) else anchor v u i := by
  rw [ring_step hp v hv]
  split <;> simp [anchor_sync]

/-! A concrete, mask-independent intermediate command list.  A shear
    addresses one residue class and has a fixed list of signed read offsets. -/

abbrev Lit := Nat × Bool

def test (w : Mask p) (i : Site p) (ls : List Lit) : Bool :=
  ls.all fun e => w (shift i e.1) == e.2

def previous (a r : Nat) : Nat → List Lit
  | 0 => []
  | j+1 => previous a r j ++ [(gap (period a) (start a j) r, true)]

def guards (a j r : Nat) : List Lit :=
  (0,true) :: (gap (period a) (start a j) r,false) :: previous a r j

theorem previous_eq (w : Mask p) (i : Site p) :
    test w i (previous a (phase a i) j) = prefixOn a w i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold test at *
    simp only [previous,List.all_append,ih,List.all_cons,List.all_nil]
    simp [prefixOn,sample,distance]

theorem guards_eq (w : Mask p) (i : Site p) :
    test w i (guards a j (phase a i)) = (w i && gate a j w i) := by
  have ht := previous_eq (a:=a) (j:=j) w i
  unfold test at *
  simp only [guards,List.all_cons,shift_zero,ht]
  simp [gate,sample,distance,Bool.and_comm]

theorem guards_bound {r : Nat} (hr : r < period a) (hj : j < width a) :
    (guards a j r).length = j+2 ∧ ∀ e ∈ guards a j r, e.1 < period a := by
  have hprev : (previous a r j).length = j ∧
      ∀ e ∈ previous a r j, e.1 < period a := by
    induction j with
    | zero => simp [previous]
    | succ j ih =>
      have h := ih (by omega)
      have hb := (gap_spec (start_lt (show j < width a by omega)) hr).1
      refine ⟨by simp [previous,h.1],?_⟩
      intro e he
      rw [previous,List.mem_append,List.mem_singleton] at he
      rcases he with he|rfl
      · exact h.2 e he
      · exact hb
  have hb := (gap_spec (start_lt hj) hr).1
  refine ⟨by simp [guards,hprev.1],?_⟩
  intro e he
  rw [guards,List.mem_cons,List.mem_cons] at he
  rcases he with rfl|rfl|he
  · exact period_pos a
  · exact hb
  · exact hprev.2 e he

/-- The low bit and the high bit are the two coordinates of Ring.encode. -/
def low (b : Bool) (u : Option T) : Option T :=
  decode (bitXor (encode u).1 b,(encode u).2)

inductive Local where
  | swap | cnot | flipHi

def perm (l : Local) (u : Option T) : Option T :=
  let e := encode u
  match l with
  | .swap => decode (e.2,e.1)
  | .cnot => decode (e.1,bitXor e.2 e.1)
  | .flipHi => decode (e.1,!e.2)

/-- The reserved inputs are not accessed by a bulk command. -/
def bulkMask (reserved w : Mask p) : Mask p := fun i =>
  if reserved i then false else w i

def bulk (reserved w : Mask p) (u : Data p) : Data p :=
  fun i => low (bulkMask reserved w i) (u i)

inductive Cmd where
  | special
  | readBulk
  | point (r : Nat) (l : Local)
  | minus (r : Nat) (ls : List Lit)

def perform (a : Nat) (reserved w : Mask p) : Cmd → Data p → Data p
  | .special, u => sync w u
  | .readBulk, u => bulk reserved w u
  | .point r l, u => fun i => if phase a i = r then perm l (u i) else u i
  | .minus r ls, u => fun i =>
      if phase a i = r ∧ test w i ls = true then
        (u i).map (fun value => sub value ((u (shift i 1)).getD T.z))
      else u i

def run (a : Nat) (reserved w : Mask p) : List Cmd → Data p → Data p
  | [],u => u
  | c::cs,u => run a reserved w cs (perform a reserved w c u)

theorem run_append (reserved w : Mask p) (l r : List Cmd) (u : Data p) :
    run a reserved w (l ++ r) u = run a reserved w r (run a reserved w l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append,run,ih]

/-- Conditions checked before expansion into fixed-alphabet commands. -/
def Ordinary (a : Nat) : Cmd → Prop
  | .special => False
  | .readBulk => True
  | .point r _ => r < period a
  | .minus r ls => r < period a ∧ ls.length ≤ width a + 1 ∧
      ∀ e ∈ ls, e.1 < period a

def shear (a j n : Nat) : Cmd :=
  let r := gap (period a) (start a j) n
  .minus r (guards a j r)

theorem shear_ordinary (hn : n < period a) (hj : j < width a) :
    Ordinary a (shear a j n) := by
  have hr := (gap_spec (start_lt hj) hn).1
  obtain ⟨hl,hg⟩ := guards_bound hr hj
  exact ⟨hr,by rw [hl]; omega,hg⟩

theorem shear_layer (hn : n < period a) (hj : j < width a)
    (reserved w : Mask p) (u : Data p) :
    perform a reserved w (shear a j n) u = layer a j n w u := by
  funext i
  have hc := layer_class hj i hn
  simp only [shear,perform,layer,hc]
  by_cases hr : phase a i = gap (period a) (start a j) n
  · simp only [← hr,guards_eq]
    cases hw : w i <;> cases hg : gate a j w i <;> simp [cell,pull,hw,val]
  · simp [hr]

def scanWord (a j : Nat) : Nat → List Cmd
  | 0 => []
  | n+1 => scanWord a j n ++ [shear a j (n+1)]

def repairWord (a : Nat) : Nat → List Cmd
  | 0 => []
  | j+1 => repairWord a j ++ scanWord a j (period a - 1)

def ringWord (a : Nat) : List Cmd := .special :: repairWord a (width a)

theorem scanWord_size (hn : n < period a) (hj : j < width a) :
    (scanWord a j n).length = n ∧ ∀ c ∈ scanWord a j n, Ordinary a c := by
  induction n with
  | zero => simp [scanWord]
  | succ n ih =>
    obtain ⟨hl,hg⟩ := ih (by omega)
    refine ⟨by simp [scanWord,hl],?_⟩
    intro c h
    rw [scanWord,List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · exact hg c h
    · exact shear_ordinary hn hj

theorem repairWord_size (hn : n ≤ width a) :
    (repairWord a n).length = n*(period a-1) ∧
    ∀ c ∈ repairWord a n, Ordinary a c := by
  induction n with
  | zero => simp [repairWord]
  | succ j ih =>
    have h := period_pos a
    obtain ⟨hl,hg⟩ := ih (by omega)
    obtain ⟨ht,hu⟩ := scanWord_size (show period a - 1 < period a by omega)
      (show j < width a from hn)
    refine ⟨by simp [repairWord,hl,ht,Nat.succ_mul],?_⟩
    intro c hc
    rw [repairWord,List.mem_append] at hc
    exact hc.elim (hg c) (hu c)

theorem run_scanWord (hn : n < period a) (hj : j < width a)
    (reserved w : Mask p) (u : Data p) :
    run a reserved w (scanWord a j n) u = scan a j w u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scanWord,run_append,ih (by omega),run,run,shear_layer hn hj,scan]

theorem run_repairWord (hn : n ≤ width a) (reserved w : Mask p) (u : Data p) :
    run a reserved w (repairWord a n) u = repairs a w u n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    have h := period_pos a
    rw [repairWord,run_append,ih (by omega),
        run_scanWord (by omega) (show j < width a from hn),repairs]

theorem run_ringWord (hp : 2*a+5 ≤ p) (reserved v : Mask p) (hv : Fresh a v)
    (x : Clock) (u : Data p) :
    run a reserved (newMask a v x) (ringWord a) u =
      if zero x (width a) then sync v u else u := by
  rw [ringWord,run,run_repairWord (Nat.le_refl _)]
  exact ring_step hp v hv x u

/-! A concrete seven-letter correction: swap, M C M C, flip high, swap.
    M is the new bulk command alone. The commutator acts on the chosen
    class; outside that class its two bulk reads cancel. -/

theorem low_twice (b : Bool) (u : Option T) : low b (low b u) = u := by
  rcases u with _|t
  · cases b <;> rfl
  · cases b <;> cases t <;> rfl

theorem low_complement (b : Bool) (u : Option T) : low (!b) (low b u) = low true u := by
  rcases u with _|t
  · cases b <;> rfl
  · cases b <;> cases t <;> rfl

theorem low_correction (b : Bool) (u : Option T) :
    perm .swap (perm .flipHi
      (perm .cnot (low b (perm .cnot (low b (perm .swap u)))))) =
      low (!b) u := by
  rcases u with _|t
  · cases b <;> rfl
  · cases b <;> cases t <;> rfl

def patch (r : Nat) : List Cmd :=
  [.point r .swap, .readBulk, .point r .cnot, .readBulk,
   .point r .cnot, .point r .flipHi, .point r .swap]

theorem run_patch (reserved w : Mask p) (r : Nat) (u : Data p) (i : Site p) :
    run a reserved w (patch r) u i =
      if phase a i = r then low (!(bulkMask reserved w i)) (u i) else u i := by
  by_cases h : phase a i = r
  · simp only [patch,run,perform,bulk,h,↓reduceIte,low_correction]
  · simp only [patch,run,perform,bulk,h,↓reduceIte,low_twice]

def patches (a : Nat) : Nat → List Cmd
  | 0 => []
  | n+1 => patches a n ++ patch (start a n)

def bulkWord (a : Nat) : List Cmd := .readBulk :: patches a (width a)

theorem miss_patch (reserved w : Mask p) (u : Data p) (i : Site p)
    (h : ∀ k < n, phase a i ≠ start a k) :
    run a reserved w (patches a n) u i = u i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [patches,run_append,run_patch,ite_eq_right (h n (by omega))]
    exact ih (fun k hk => h k (by omega))

theorem hit_patch (reserved w : Mask p) (u : Data p) (i : Site p)
    (hj : j < n) (hn : n ≤ width a) (h : phase a i = start a j) :
    run a reserved w (patches a n) u i = low (!(bulkMask reserved w i)) (u i) := by
  have miss : run a reserved w (patches a j) u i = u i := by
    apply miss_patch
    intro k hk he
    have := unique_here (by omega) (by omega) h he
    omega
  induction n with
  | zero => omega
  | succ n ih =>
    rw [patches,run_append,run_patch]
    by_cases e : n = j
    · rw [e,ite_eq_left h,miss]
    · have he : phase a i ≠ start a n := by
        intro he
        exact e (unique_here (by omega) (by omega) he h)
      rw [ite_eq_right he,ih (by omega) (by omega)]

def Reserved (reserved : Mask p) : Prop := ∀ i, reserved i = true → ¬ 3 ∣ i.val

/-- Every bit of a reserved port mask is ignored by the correction.
    The extra-tape bits and all older clocks may have arbitrary values. -/
theorem run_bulkWord (ha : 0 < a) (reserved v : Mask p)
    (hr : Reserved reserved) (hv : Fresh a v) (x : Clock) (u : Data p) :
    run a reserved (newMask a v x) (bulkWord a) u = bulk reserved v u := by
  funext i
  rw [bulkWord,run,perform]
  by_cases h : ∃ j < width a, phase a i = start a j
  · obtain ⟨j,hj,he⟩ := h
    have hn : reserved i = false := by
      cases ht : reserved i with
      | false => rfl
      | true => exact (hr i ht (not_reserved ha (belongs he))).elim
    rw [hit_patch _ _ _ _ hj (Nat.le_refl _) he]
    unfold bulk
    rw [low_complement]
    simp [bulkMask,hn,hv i j hj he]
  · have hh : ∀ j < width a, phase a i ≠ start a j := fun j hj he => h ⟨j,hj,he⟩
    rw [miss_patch _ _ _ _ hh]
    simp only [bulk,bulkMask,newMask,untouched v x i hh]

/-- A syntactic certificate for words containing no reserved-port reads. -/
def PortFree (a : Nat) : Cmd → Prop
  | .readBulk => True
  | .point r _ => r < period a
  | _ => False

theorem patch_portFree {r : Nat} (hr : r < period a) : ∀ c ∈ patch r, PortFree a c := by
  intro c hc
  simp only [patch,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [PortFree,hr]

theorem patches_size (hn : n ≤ width a) :
    (patches a n).length = 7*n ∧ ∀ c ∈ patches a n, PortFree a c := by
  induction n with
  | zero => simp [patches]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    refine ⟨by simp [patches,hl,patch,Nat.mul_succ],?_⟩
    intro c h
    rw [patches,List.mem_append] at h
    exact h.elim (hu c) (patch_portFree (start_lt (show n < width a from hn)) c)

theorem bulkWord_size (a : Nat) :
    (bulkWord a).length = 7*width a+1 ∧ ∀ c ∈ bulkWord a, PortFree a c := by
  obtain ⟨hl,hu⟩ := patches_size (Nat.le_refl (width a))
  refine ⟨by simp [bulkWord,hl],?_⟩
  intro c h
  rw [bulkWord,List.mem_cons] at h
  rcases h with rfl|h
  · trivial
  · exact hu _ h

theorem run_portFree (reserved w w' : Mask p)
    (agree : ∀ i, reserved i = false → w i = w' i) (ls : List Cmd)
    (hl : ∀ c ∈ ls, PortFree a c) (u : Data p) :
    run a reserved w ls u = run a reserved w' ls u := by
  induction ls generalizing u with
  | nil => rfl
  | cons c cs ih =>
    have h := hl c (List.mem_cons_self ..)
    have he : perform a reserved w c u = perform a reserved w' c u := by
      cases c with
      | special => exact False.elim h
      | minus => exact False.elim h
      | point => rfl
      | readBulk =>
        funext i
        cases hr : reserved i with
        | false => simp [perform,bulk,bulkMask,hr,agree i hr]
        | true => simp [perform,bulk,bulkMask,hr]
    rw [run,run,he]
    exact ih (fun g hg => hl g (List.mem_cons_of_mem _ hg)) _

/-! Interaction with a subsequent step. -/

theorem reserved_kept (ha : 0 < a) (reserved v : Mask p)
    (hr : Reserved reserved) (x : Clock) (i : Site p) (hi : reserved i = true) :
    newMask a v x i = v i := by
  exact untouched v x i (fun _ _ he => hr i hi (not_reserved ha (belongs he)))

theorem fresh_kept {b : Nat} (hne : a ≠ b)
    (v : Mask p) (hv : Fresh b v) (x : Clock) : Fresh b (newMask a v x) := by
  intro i j hj h
  have hu : ∀ k < width a, phase a i ≠ start a k := by
    intro k hk he
    exact hne (unique_tap hk hj (belongs he) (belongs h)).1
  exact (untouched v x i hu).trans (hv i j hj h)

/-- Letterwise additional control by one unchanged external bit. -/
def controlled (a : Nat) (reserved w : Mask p) (b : Bool) : List Cmd → Data p → Data p
  | [],u => u
  | c::cs,u => controlled a reserved w b cs (if b then perform a reserved w c u else u)

theorem controlled_eq (reserved w : Mask p) (b : Bool) (cs : List Cmd) (u : Data p) :
    controlled a reserved w b cs u = if b then run a reserved w cs u else u := by
  induction cs generalizing u with
  | nil => cases b <;> rfl
  | cons c cs ih => cases b <;> simp only [controlled,run,ih,↓reduceIte,Bool.false_eq_true]

/-- A translated instance of Wiring.selector suffices for every static class. -/
theorem class_selector (hp : 2*a+5 ≤ p) {r : Nat} (hr : r < period a) :
    ∃ d < period a, ∀ i : Site p,
      phase a i = r ↔
        Color (shift i d).val 1 ∧ Color (shift (shift i d) (3^(2*a+4))).val 2 := by
  let q := 3^(2*a+4)
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hl : period a = 3*q := by
    unfold period q
    rw [show 2*a+5 = (2*a+4)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have hlt : q < period a := by omega
  let d := gap (period a) q r
  have hd : d < period a := (gap_spec hlt hr).1
  refine ⟨d,hd,?_⟩
  intro i
  have hw := selector (shift i d).isLt (show 0 < 2*a+4 by omega) (by omega)
  have hc : phase a (shift i d) = q ↔
      Color (shift i d).val 1 ∧ Color (shift (shift i d) q).val 2 := by
    unfold phase
    rw [hl]
    exact hw.symm
  rw [← hc,phase_shift hp]
  have he : (r+d) % period a = q := (gap_spec hlt hr).2
  constructor
  · intro h
    rw [h,he]
  · intro h
    rw [Nat.add_comm] at h he
    exact (gap_unique hd (phase_lt a i) h).symm.trans (gap_unique hd hr he)

/-- Only the finite physical clock is required. -/
def clockInput (x : Fin (width a) → Bool) : Clock :=
  fun i => if h : i < width a then x ⟨i,h⟩ else false

theorem clock_zero (x : Fin (width a) → Bool) :
    zero (clockInput x) (width a) = true ↔ ∀ i, x i = false := by
  rw [zero_iff]
  constructor
  · intro h i
    simpa only [clockInput,dite_eq_left i.isLt] using h i.val i.isLt
  · intro h k hk
    simp [clockInput,hk,h]

/-- Two words depending only on a. One has a single special letter followed
    by a bounded guarded-shear word. The other uses no reserved ports.
    This is an intermediate alphabet, not the physical constant alphabet. -/
theorem two_words (a : Nat) (ha : 0 < a) :
    ∃ U V : List Cmd,
      U.length = width a * (period a - 1) ∧ (∀ c ∈ U, Ordinary a c) ∧
      V.length = 7 * width a + 1 ∧ (∀ c ∈ V, PortFree a c) ∧
      ∀ p, 2*a+5 ≤ p → ∀ reserved v : Mask p, Reserved reserved → Fresh a v →
        ∀ (x : Fin (width a) → Bool) (u : Data p),
          let w := newMask a v (clockInput x)
          ((∀ i, x i = false) → run a reserved w (.special :: U) u = sync v u) ∧
          ((∃ i, x i = true) → run a reserved w (.special :: U) u = u) ∧
          (run a reserved w V u = bulk reserved v u) ∧
          (∀ b, controlled a reserved w b V u = if b then bulk reserved v u else u) := by
  obtain ⟨hl,hu⟩ := repairWord_size (Nat.le_refl (width a))
  obtain ⟨hk,hv⟩ := bulkWord_size a
  refine ⟨repairWord a (width a),bulkWord a,hl,hu,hk,hv,?_⟩
  intro p hp reserved v hr hf x u
  have h := run_ringWord hp reserved v hf (clockInput x) u
  have g := run_bulkWord ha reserved v hr hf (clockInput x) u
  refine ⟨?_,?_,g,?_⟩
  · intro hz
    rw [(clock_zero x).mpr hz] at h
    exact h
  · rintro ⟨i,hi⟩
    have hn : zero (clockInput x) (width a) ≠ true := by
      intro he
      have ht := (clock_zero x).mp he i
      rw [hi] at ht
      contradiction
    rw [ite_eq_right hn] at h
    exact h
  · intro b
    rw [controlled_eq,g]

#print axioms anchor_sync
#print axioms anchor_inj
#print axioms sync_inj
#print axioms fresh_of_layout
#print axioms triples_disjoint
#print axioms first_iff
#print axioms scan_progress
#print axioms ring_step
#print axioms ring_step_list
#print axioms shear_layer
#print axioms repairWord_size
#print axioms run_ringWord
#print axioms run_patch
#print axioms run_bulkWord
#print axioms bulkWord_size
#print axioms run_portFree
#print axioms reserved_kept
#print axioms fresh_kept
#print axioms class_selector
#print axioms two_words

end ReturnFocus.Sweep
