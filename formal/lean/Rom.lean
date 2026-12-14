prelude
import Init.Omega
import Init.Data.Fin.Lemmas
import Init.Data.Bool
import Init.TacticsExtra
import Init.Classical
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise

/-!
Finite identities for the XOR colour-ROM used in the clock-absorption step.
No assumptions on the contents of the data cells, borrowed bits or suffix.
The digit count of the ring is p+1, so that it always has a digit zero.
-/

namespace ClockROM

variable {A : Type} {p s c : Nat}

-- Only a single physical control wire is needed for this pulse.
def pulse (g : A → A) (v : Bool × A) : Bool × A :=
  (v.1, if v.1 then g v.2 else v.2)

def inject (f : Bool) (v : Bool × A) : Bool × A :=
  (v.1 ^^ f, v.2)

def borrowed (f : Bool) (g : A → A) (v : Bool × A) : Bool × A :=
  pulse g (inject f (pulse g (inject f v)))

theorem borrowed_eq (f : Bool) (g : A → A) (hg : ∀ a, g (g a) = a)
    (v : Bool × A) :
    borrowed f g v = (v.1, if f then g v.2 else v.2) := by
  rcases v with ⟨z, a⟩
  cases z <;> cases f <;> simp [borrowed, pulse, inject, hg]

-- Two tape touches on opposite sides of a borrowed-port exchange.
def swapFirst (v : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (v.2.1, v.1, v.2.2)

def swapSecond (v : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (v.2.2, v.2.1, v.1)

theorem port_swap (z a b : Bool) :
    swapFirst (swapSecond (swapFirst (z, a, b))) = (z, b, a) := rfl

abbrev Ix (p : Nat) := Fin (p+1)

-- Two fixed reflections of a cycle; their composition advances one position.
def negIndex (i : Ix p) : Ix p :=
  if h : i.val = 0 then 0 else ⟨p+1-i.val, by omega⟩

theorem negIndex_twice (i : Ix p) : negIndex (negIndex i) = i := by
  apply Fin.ext
  unfold negIndex
  split <;> simp only [Fin.val_zero]
  · simp_all
  · split <;> simp only [Fin.val_zero] <;> omega

def nextIx (i : Ix p) := negIndex i.rev
def prevIx (i : Ix p) := (negIndex i).rev

@[simp] theorem next_prev (i : Ix p) : nextIx (prevIx i) = i := by
  simp [nextIx, prevIx, negIndex_twice]

@[simp] theorem prev_next (i : Ix p) : prevIx (nextIx i) = i := by
  simp [nextIx, prevIx, negIndex_twice]

def forward : Nat → Ix p → Ix p
  | 0, i => i
  | n+1, i => nextIx (forward n i)

def backward : Nat → Ix p → Ix p
  | 0, i => i
  | n+1, i => backward n (prevIx i)

@[simp] theorem forward_backward (n : Nat) (i : Ix p) :
    forward n (backward n i) = i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [forward, backward, ih]

@[simp] theorem backward_forward (n : Nat) (i : Ix p) :
    backward n (forward n i) = i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [forward, backward, ih]

theorem forward_origin (n : Nat) (hn : n < p + 1) :
    forward n (0 : Ix p) = ⟨n, hn⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward, ih (by omega)]
    apply Fin.ext
    simp only [nextIx, negIndex, Fin.val_rev]
    split <;> simp only [Fin.val_zero] <;> omega

-- A tape read rotates the desired bit to the sole terminal, then rotates back.
def tapeQuery (i : Ix p) (v : Bool × (Ix p → Bool)) : Bool × (Ix p → Bool) :=
  let atFront := fun j => v.2 (forward i.val j)
  (v.1 ^^ atFront 0, fun j => atFront (backward i.val j))

theorem tapeQuery_eq (i : Ix p) (v : Bool × (Ix p → Bool)) :
    tapeQuery i v = (v.1 ^^ v.2 i, v.2) := by
  simp [tapeQuery, forward_origin i.val i.isLt]

inductive Digit where
  | zero | one | two

def swap01 : Digit → Digit
  | .zero => .one
  | .one => .zero
  | .two => .two

@[simp] theorem swap01_twice (a) : swap01 (swap01 a) = a := by cases a <;> rfl

abbrev Site (p : Nat) := Ix p → Digit
def origin : Site p := fun _ => .zero

def atZero (u : Site p) : Site p :=
  fun j => if j = 0 then swap01 (u j) else u j

-- Move digit i to the front, flip 0/1 there, and undo each rotation.
def atDigit (i : Ix p) (u : Site p) : Site p :=
  fun j => atZero (fun k => u (forward i.val k)) (backward i.val j)

theorem atDigit_eval (i : Ix p) (u : Site p) (j : Ix p) :
    atDigit i u j = if j = i then swap01 (u j) else u j := by
  have h : backward i.val j = 0 ↔ j = i := by
    constructor
    · intro eq
      have eq' := congrArg (forward i.val) eq
      simpa only [forward_backward, forward_origin i.val i.isLt] using eq'
    · intro eq
      rw [eq]
      exact (congrArg (backward i.val) (forward_origin i.val i.isLt).symm).trans
        (backward_forward _ _)
  simp only [atDigit, atZero, h, forward_backward]

theorem atDigit_twice (i : Ix p) (u : Site p) : atDigit i (atDigit i u) = u := by
  funext j
  simp only [atDigit_eval]
  split <;> simp

-- Each site contains both physical bits. The payload A can hold an arbitrary suffix.
abbrev Body (p : Nat) (A : Type) := (Site p → Bool × Bool) × A
abbrev Work (p : Nat) (A : Type) := Bool × Body p A

def permBody (t : Site p → Site p) (b : Body p A) : Body p A :=
  (fun i => b.1 (t i), b.2)

theorem atDigit_body_twice (i : Ix p) (b : Body p A) :
    permBody (atDigit i) (permBody (atDigit i) b) = b := by
  simp [permBody, atDigit_twice]

-- Actual address circuit. The same dirty work bit is reused at each digit.
def walk (m : Ix p → Bool) : Nat → Work p A → Work p A
  | 0, v => v
  | k+1, v =>
    let w := walk m k v
    if hk : k < p+1 then
      let i : Ix p := ⟨k, hk⟩
      borrowed (m i) (permBody (atDigit i)) w
    else w

def flip (m : Ix p → Bool) (k : Nat) (u : Site p) : Site p :=
  fun j => if j.val < k ∧ m j = true then swap01 (u j) else u j

theorem flip_twice (m : Ix p → Bool) (k : Nat) (u : Site p) :
    flip m k (flip m k u) = u := by
  funext j
  simp only [flip]
  split <;> simp

theorem flip_step (m : Ix p → Bool) (k : Nat) (hk : k < p+1) (u : Site p) :
    flip m (k+1) u = flip m k (if m ⟨k,hk⟩ then atDigit ⟨k,hk⟩ u else u) := by
  funext j
  by_cases hj : j = ⟨k,hk⟩
  · subst j
    cases h : m ⟨k,hk⟩ <;> simp [h, flip, atDigit_eval]
  · have hn : j.val ≠ k := fun e => hj (Fin.ext e)
    have iff : j.val < k+1 ↔ j.val < k := by omega
    cases h : m ⟨k,hk⟩ <;> simp [flip, iff, atDigit_eval, hj]

theorem walk_eq (m : Ix p → Bool) (k : Nat) (hk : k ≤ p+1) (v : Work p A) :
    walk m k v = (v.1, permBody (flip m k) v.2) := by
  induction k with
  | zero =>
    have h : flip m 0 = id := by
      funext u j
      simp [flip]
    simp [walk, h, permBody]
  | succ k ih =>
    have lt : k < p+1 := by omega
    simp only [walk, dite_eq_left lt, borrowed_eq _ _ (atDigit_body_twice _), ih (by omega)]
    have ht := flip_step m k lt
    cases h : m ⟨k,lt⟩ <;> simp [permBody, ht, h]

-- Physical XOR colour. No hypothesis constrains any colour other than the read site.
def colourCell (bit : Bool) (a : Bool × Bool) : Bool × Bool :=
  (a.1 ^^ bit, a.2)

theorem colourCell_twice (bit : Bool) (a : Bool × Bool) :
    colourCell bit (colourCell bit a) = a := by
  simp [colourCell]

def raw (β : Site p → Bool) (b : Body p A) : Body p A :=
  (fun i => colourCell (β i) (b.1 i), b.2)

theorem raw_twice (β : Site p → Bool) (b : Body p A) : raw β (raw β b) = b := by
  simp [raw, colourCell_twice]

def rom (β : Site p → Bool) (v : Work p A) : Work p A :=
  (v.1, raw β v.2)

theorem rom_twice (β : Site p → Bool) (v : Work p A) : rom β (rom β v) = v := by
  simp [rom, raw_twice]

def visit (β : Site p → Bool) (m : Ix p → Bool) (k : Nat) (v : Work p A) :
    Work p A :=
  walk m k (rom β (walk m k v))

theorem visit_eq (β : Site p → Bool) (m : Ix p → Bool) (k : Nat)
    (hk : k ≤ p+1) (v : Work p A) :
    visit β m k v = rom (fun i => β (flip m k i)) v := by
  simp only [visit, walk_eq _ _ hk, rom, raw, permBody, flip_twice]

-- A single CNOT (w=true), or a Toffoli when the extra input w is used.
def tap (w : Bool) (u : Bool × Work p A) : Bool × Work p A :=
  (u.1 ^^ ((u.2.2.1 origin).1 && w), u.2)

def excursion (β : Site p → Bool) (m : Ix p → Bool) (k : Nat)
    (u : Bool × Work p A) : Bool × Work p A :=
  (u.1, visit β m k u.2)

def query (β : Site p → Bool) (m : Ix p → Bool) (k : Nat)
    (w : Bool) (u : Bool × Work p A) : Bool × Work p A :=
  tap w (excursion β m k (tap w (excursion β m k u)))

theorem readXor (z a b w : Bool) :
    (z ^^ ((a ^^ b) && w) ^^ (a && w)) = (z ^^ (b && w)) := by
  cases z <;> cases a <;> cases b <;> cases w <;> rfl

theorem query_eq (β : Site p → Bool) (m : Ix p → Bool) (k : Nat)
    (hk : k ≤ p+1) (w : Bool) (u : Bool × Work p A) :
    query β m k w u = inject (β (flip m k origin) && w) u := by
  simp only [query, excursion, tap, visit_eq _ _ _ hk, rom_twice, inject]
  simp only [rom, raw, colourCell, readXor]

-- The semantic target g may even change the work bit used by the next address call.
def guarded (β : Site p → Bool) (m : Ix p → Bool) (k : Nat) (w : Bool)
    (g : Work p A → Work p A) (v : Bool × Work p A) : Bool × Work p A :=
  pulse g (query β m k w (pulse g (query β m k w v)))

theorem guarded_eq (β : Site p → Bool) (m : Ix p → Bool) (k : Nat)
    (hk : k ≤ p+1) (w : Bool) (g : Work p A → Work p A)
    (hg : ∀ t, g (g t) = t) (v : Bool × Work p A) :
    guarded β m k w g v =
    (v.1, if β (flip m k origin) && w then g v.2 else v.2) := by
  simp only [guarded, query_eq _ _ _ hk]
  exact borrowed_eq _ _ hg v

theorem guarded_rom (β : Site p → Bool) (m : Ix p → Bool) (k : Nat)
    (hk : k ≤ p+1) (w : Bool) (v : Bool × Work p A) :
    guarded β m k w (rom β) v =
    (v.1, if β (flip m k origin) && w then rom β v.2 else v.2) :=
  guarded_eq _ _ _ hk _ _ (rom_twice β) _

-- The tag uses binary digits in the ternary positions s..s+c-1.
-- The highest nonzero digit s+c distinguishes all different clock lengths.
def wordBit (x : Fin s → Bool) (tag : Fin c → Bool) (j : Ix p) : Bool :=
  if hx : j.val < s then x ⟨j.val,hx⟩
  else if ht : j.val < s + c then tag ⟨j.val - s, by omega⟩
  else decide (j.val = s + c)

def address (p : Nat) (x : Fin s → Bool) (tag : Fin c → Bool) : Site p :=
  flip (wordBit x tag) (s+c+1) origin

def encoded (b : Bool) : Digit := if b then .one else .zero

theorem encoded_inj {a b : Bool} (h : encoded a = encoded b) : a = b := by
  cases a <;> cases b <;> simp_all [encoded]

theorem data_digit (x : Fin s → Bool) (tag : Fin c → Bool) (fit : s+c ≤ p)
    (i : Fin s) :
    address p x tag ⟨i.val,by omega⟩ = encoded (x i) := by
  have hi : i.val < s+c+1 := by omega
  simp [address, flip, wordBit, i.isLt, hi, origin, encoded, swap01]

theorem tag_digit (x : Fin s → Bool) (tag : Fin c → Bool) (fit : s+c ≤ p)
    (i : Fin c) :
    address p x tag ⟨s+i.val,by omega⟩ = encoded (tag i) := by
  have hi : s+i.val < s+c+1 := by omega
  have ht : s+i.val < s+c := by omega
  have hn : ¬ s+i.val < s := by omega
  simp [address, flip, wordBit, ht, hi, hn, origin, encoded, swap01]

theorem different_length {t : Nat} (x : Fin s → Bool) (u : Fin t → Bool)
    (a b : Fin c → Bool) (h : s < t) (fit : t+c ≤ p) :
    address p x a ≠ address p u b := by
  intro he
  have atTop := congrFun he (⟨t+c, by omega⟩ : Ix p)
  have low : ¬ t+c < s+c+1 := by omega
  have high : ¬ t+c < t := by omega
  simp [address, flip, wordBit, origin, low, high, swap01] at atTop

-- A key is independent of all unassigned colour bits.
structure Key (c : Nat) where
  len : Nat
  data : Fin len → Bool
  tag : Fin c → Bool

def location (p : Nat) (e : Key c) := address p e.data e.tag

theorem locations_inj (a b : Key c) (ha : a.len+c ≤ p) (hb : b.len+c ≤ p)
    (h : location p a = location p b) : a = b := by
  rcases a with ⟨s,x,u⟩
  rcases b with ⟨t,y,v⟩
  change s+c ≤ p at ha
  change t+c ≤ p at hb
  change address p x u = address p y v at h
  have hst : s=t := by
    by_cases lt : s<t
    · exact False.elim (different_length x y u v lt hb h)
    by_cases gt : t<s
    · exact False.elim (different_length y x v u gt ha h.symm)
    omega
  subst t
  have he : x=y := by
    funext i
    apply encoded_inj
    rw [← data_digit x u ha i, ← data_digit y v hb i, h]
  have hf : u=v := by
    funext i
    apply encoded_inj
    rw [← tag_digit x u ha i, ← tag_digit y v hb i, h]
  rw [he,hf]

-- A total table on symbolic keys can include arbitrary values at levels not used yet.
-- This definition supplies the actual hardwired colour, not an oracle assumption.
noncomputable def install (p : Nat) (table : Key c → Bool) : Site p → Bool := by
  classical
  exact fun i => decide (∃ e : Key c,
    e.len+c ≤ p ∧ location p e = i ∧ table e = true)

theorem install_lookup (table : Key c → Bool) (e : Key c) (he : e.len+c ≤ p) :
    install p table (location p e) = table e := by
  apply Bool.eq_iff_iff.mpr
  simp only [install, decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,h,ht⟩
    exact (locations_inj a e ha he h) ▸ ht
  · intro h
    exact ⟨e, he, rfl, h⟩

theorem query_installed (table : Key c → Bool) (e : Key c) (he : e.len+c ≤ p)
    (w : Bool) (v : Bool × Work p A) :
    query (install p table) (wordBit e.data e.tag) (e.len+c+1) w v =
    (v.1 ^^ (table e && w), v.2) := by
  rw [query_eq _ _ _ (by omega)]
  change inject (install p table (location p e) && w) v = _
  rw [install_lookup _ _ he]
  rfl

theorem query_independent (f g : Key c → Bool) (e : Key c) (he : e.len+c ≤ p)
    (h : f e = g e) (w : Bool) (v : Bool × Work p A) :
    query (install p f) (wordBit e.data e.tag) (e.len+c+1) w v =
    query (install p g) (wordBit e.data e.tag) (e.len+c+1) w v := by
  rw [query_installed _ _ he, query_installed _ _ he, h]

theorem guard_installed (table : Key c → Bool) (e : Key c) (he : e.len+c ≤ p)
    (w : Bool) (g : Work p A → Work p A) (hg : ∀ t, g (g t) = t)
    (v : Bool × Work p A) :
    guarded (install p table) (wordBit e.data e.tag) (e.len+c+1) w g v =
    (v.1, if table e && w then g v.2 else v.2) := by
  rw [guarded_eq _ _ _ (by omega) _ _ hg]
  change (v.1, if install p table (location p e) && w then g v.2 else v.2) = _
  rw [install_lookup _ _ he]

-- Even if the target is the very ROM used by its selector, the uninitialized
-- control wire and address scratch are returned, with exactly one raw XOR if enabled.
theorem self_read (table : Key c → Bool) (e : Key c) (he : e.len+c ≤ p)
    (w z scratch : Bool) (b : Body p A) :
    guarded (install p table) (wordBit e.data e.tag) (e.len+c+1) w
      (rom (install p table)) (z, scratch, b) =
    (z, scratch, if table e && w then raw (install p table) b else b) := by
  rw [guard_installed table e he _ _ (rom_twice _)]
  split <;> rfl

-- Physical refinement. Source tape may contain an arbitrary suffix after
-- the first s positions. Each nonconstant digit uses tapeQuery at the terminal.
variable {t : Nat}
abbrev Tape (t : Nat) := Ix t → Bool
abbrev Device (t p : Nat) (A : Type) := Tape t × Work p A

def front (hs : s ≤ t+1) (a : Tape t) : Fin s → Bool :=
  fun j => a ⟨j.val, by omega⟩

def fetch (hs : s ≤ t+1) (tag : Fin c → Bool) (i : Ix p)
    (v : Device t p A) : Device t p A :=
  if h : i.val < s then
    let r := tapeQuery (⟨i.val,by omega⟩ : Ix t) (v.2.1, v.1)
    (r.2, r.1, v.2.2)
  else
    (v.1, inject (wordBit (fun _ : Fin s => false) tag i) v.2)

theorem fetch_eq (hs : s ≤ t+1) (tag : Fin c → Bool) (i : Ix p)
    (v : Device t p A) :
    fetch hs tag i v =
    (v.1, inject (wordBit (front hs v.1) tag i) v.2) := by
  by_cases h : i.val < s
  · simp [fetch, h, tapeQuery_eq, wordBit, front, inject]
  · simp [fetch, h, wordBit]

def applyDevice (g : Work p A → Work p A) (v : Device t p A) : Device t p A :=
  (v.1, g v.2)

def realStep (hs : s ≤ t+1) (tag : Fin c → Bool) (i : Ix p)
    (v : Device t p A) : Device t p A :=
  let P := applyDevice (A := A) (t := t) (pulse (permBody (atDigit i)))
  P (fetch hs tag i (P (fetch hs tag i v)))

theorem realStep_eq (hs : s ≤ t+1) (tag : Fin c → Bool) (i : Ix p)
    (v : Device t p A) :
    realStep hs tag i v =
    (v.1, borrowed (wordBit (front hs v.1) tag i) (permBody (atDigit i)) v.2) := by
  simp only [realStep, applyDevice, fetch_eq, borrowed]

def realWalk (hs : s ≤ t+1) (tag : Fin c → Bool) : Nat → Device t p A → Device t p A
  | 0, v => v
  | k+1, v =>
    let u := realWalk hs tag k v
    if hk : k < p+1 then realStep hs tag ⟨k,hk⟩ u else u

theorem realWalk_eq (hs : s ≤ t+1) (tag : Fin c → Bool) (k : Nat)
    (v : Device t p A) :
    realWalk hs tag k v = (v.1, walk (wordBit (front hs v.1) tag) k v.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [realWalk, ih, walk]
    split <;> simp only [realStep_eq]

def realVisit (hs : s ≤ t+1) (tag : Fin c → Bool) (β : Site p → Bool)
    (v : Device t p A) : Device t p A :=
  let d := realWalk (p := p) (A := A) hs tag (s+c+1)
  d (applyDevice (rom β) (d v))

theorem realVisit_eq (hs : s ≤ t+1) (tag : Fin c → Bool) (β : Site p → Bool)
    (v : Device t p A) :
    realVisit hs tag β v = (v.1, visit β (wordBit (front hs v.1) tag) (s+c+1) v.2) := by
  simp only [realVisit, realWalk_eq, applyDevice, visit]

def realQuery (hs : s ≤ t+1) (tag : Fin c → Bool) (β : Site p → Bool)
    (w : Bool) (v : Bool × Device t p A) : Bool × Device t p A :=
  let once := fun q : Bool × Device t p A =>
    let r := realVisit hs tag β q.2
    (q.1 ^^ ((r.2.2.1 origin).1 && w), r)
  once (once v)

def activeKey (hs : s ≤ t+1) (tag : Fin c → Bool) (a : Tape t) : Key c :=
  ⟨s, front hs a, tag⟩

theorem realQuery_eq (hs : s ≤ t+1) (tag : Fin c → Bool) (hp : s+c ≤ p)
    (table : Key c → Bool) (w z : Bool) (v : Device t p A) :
    realQuery hs tag (install p table) w (z,v) =
    (z ^^ (table (activeKey hs tag v.1) && w), v) := by
  have h := query_installed table (activeKey hs tag v.1) hp w (z, v.2)
  have hh := congrArg (fun r : Bool × Work p A => (r.1,v.1,r.2)) h
  simp only [query, tap, excursion, activeKey] at hh
  simp only [realQuery, realVisit_eq, activeKey]
  exact hh

def realGuard (hs : s ≤ t+1) (tag : Fin c → Bool) (β : Site p → Bool)
    (w : Bool) (g : Device t p A → Device t p A) (v : Bool × Device t p A) :=
  pulse g (realQuery hs tag β w (pulse g (realQuery hs tag β w v)))

-- g is free to change all old data and the suffix, so long as it preserves
-- the current prefix. No condition is needed on the original port values.
theorem realGuard_eq (hs : s ≤ t+1) (tag : Fin c → Bool) (hp : s+c ≤ p)
    (table : Key c → Bool) (w z : Bool) (g : Device t p A → Device t p A)
    (hg : ∀ a, g (g a) = a)
    (fixed : ∀ a, front hs (g a).1 = front hs a.1)
    (v : Device t p A) :
    realGuard hs tag (install p table) w g (z,v) =
    (z, if table (activeKey hs tag v.1) && w then g v else v) := by
  have key : activeKey hs tag (g v).1 = activeKey hs tag v.1 := by
    simp only [activeKey, fixed v]
  unfold realGuard
  rw [realQuery_eq hs tag hp]
  cases z <;> cases h : table (activeKey hs tag v.1) <;> cases w <;>
    simp [pulse, key, h, realQuery_eq hs tag hp, hg]

-- The concrete old opcode is the same whole ROM, including arbitrary
-- colours away from this query. The whole address tape and both dirty bits return.
theorem realSelf (hs : s ≤ t+1) (tag : Fin c → Bool) (hp : s+c ≤ p)
    (table : Key c → Bool) (w z scratch : Bool) (tape : Tape t) (b : Body p A) :
    realGuard hs tag (install p table) w (applyDevice (rom (install p table)))
      (z, tape, scratch, b) =
    (z, tape, scratch, if table (activeKey hs tag tape) && w
      then raw (install p table) b else b) := by
  rw [realGuard_eq hs tag hp table _ _ _ (by
       intro a
       simp [applyDevice, rom_twice]) (by intro a; rfl)]
  split <;> rfl

-- From one controlled pulse to one entire noncommutative menu.
-- A letter contains its original (optional) control as a function of the
-- current data. The pair of queries recomputes this bit independently.
abbrev Tag (c : Nat) := Fin c → Bool
abbrev Selector (c : Nat) := (s : Nat) → (Fin s → Bool) → Option (Tag c)

noncomputable def onehot (choice : Selector c) (e : Key c) : Bool := by
  classical
  exact decide (choice e.len e.data = some e.tag)

theorem match_bit (choice : Selector c) (hs : s ≤ t+1) (a : Tape t) (tag : Tag c) :
    onehot choice (activeKey hs tag a) = true ↔ choice s (front hs a) = some tag := by
  classical
  unfold onehot
  exact decide_eq_true_iff

structure Letter (hs : s ≤ t+1) (p : Nat) (A : Type) where
  op : Device t p A → Device t p A
  control : Device t p A → Bool
  twice : ∀ v, op (op v) = v
  keeps : ∀ v, front hs (op v).1 = front hs v.1
  stable : ∀ v, control (op v) = control v

def Letter.result {hs : s ≤ t+1} (g : Letter hs p A) (v : Device t p A) :
    Device t p A := if g.control v then g.op v else v

theorem Letter.result_keeps {hs : s ≤ t+1} (g : Letter hs p A) (v : Device t p A) :
    front hs (g.result v).1 = front hs v.1 := by
  unfold Letter.result
  split
  · exact g.keeps v
  · rfl

def offer {hs : s ≤ t+1} (β : Site p → Bool) (tag : Tag c) (g : Letter hs p A)
    (v : Bool × Device t p A) : Bool × Device t p A :=
  let once := fun r : Bool × Device t p A =>
    pulse g.op (realQuery hs tag β (g.control r.2) r)
  once (once v)

theorem offer_eq {hs : s ≤ t+1} (table : Key c → Bool) (tag : Tag c)
    (hp : s+c ≤ p) (g : Letter hs p A) (z : Bool) (v : Device t p A) :
    offer (install p table) tag g (z,v) =
      (z, if table (activeKey hs tag v.1) then g.result v else v) := by
  have same : offer (install p table) tag g (z,v) =
      realGuard hs tag (install p table) (g.control v) g.op (z,v) := by
    unfold offer realGuard
    dsimp only
    rw [realQuery_eq hs tag hp table (g.control v) z v]
    simp only [pulse]
    split
    · rw [g.stable]
    · rfl
  rw [same, realGuard_eq hs tag hp _ _ _ _ g.twice g.keeps]
  cases table (activeKey hs tag v.1) <;> simp [Letter.result]

def execute {hs : s ≤ t+1} (β : Site p → Bool) (ops : Tag c → Letter hs p A) :
    List (Tag c) → Bool × Device t p A → Bool × Device t p A
  | [], v => v
  | tag :: xs, v => execute β ops xs (offer β tag (ops tag) v)

-- No symbol selected: covers the ordinary portion at the special time zero.
theorem execute_skip {hs : s ≤ t+1} (choice : Selector c) (hp : s+c ≤ p)
    (ops : Tag c → Letter hs p A) (xs : List (Tag c)) (z : Bool) (v : Device t p A)
    (hn : ∀ tag ∈ xs, choice s (front hs v.1) ≠ some tag) :
    execute (install p (onehot choice)) ops xs (z,v) = (z,v) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [execute, offer_eq _ _ hp]
    have h : onehot choice (activeKey hs i v.1) ≠ true :=
      fun e => hn i (by simp) ((match_bit choice hs v.1 i).mp e)
    rw [ite_eq_right h]
    exact ih fun j hj => hn j (by simp [hj])

-- The selected symbol can alter other symbols' controls and the old suffix.
-- No commutation or uniform initial values of those controls are assumed.
theorem execute_select {hs : s ≤ t+1} (choice : Selector c) (hp : s+c ≤ p)
    (ops : Tag c → Letter hs p A) (xs : List (Tag c)) (z : Bool) (v : Device t p A)
    (i : Tag c) (hd : xs.Nodup) (hi : i ∈ xs)
    (pick : choice s (front hs v.1) = some i) :
    execute (install p (onehot choice)) ops xs (z,v) = (z,(ops i).result v) := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
    rw [execute, offer_eq _ _ hp]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left ((match_bit choice hs v.1 i).mpr pick)]
      apply execute_skip choice hp
      intro k hk
      rw [Letter.result_keeps, pick]
      intro eq
      exact hj ((Option.some.inj eq).symm ▸ hk)
    · have hn : choice s (front hs v.1) ≠ some j := by
        rw [pick]
        exact fun e => he (Option.some.inj e)
      have hm : onehot choice (activeKey hs j v.1) ≠ true :=
        fun e => hn ((match_bit choice hs v.1 j).mp e)
      rw [ite_eq_right hm]
      exact ih hd ((List.mem_cons.mp hi).resolve_left he)

-- This concrete letter is allowed even if its own tag occurs in the table.
def romLetter (hs : s ≤ t+1) (β : Site p → Bool) (enable : Bool) :
    Letter hs p A where
  op := applyDevice (rom β)
  control := fun _ => enable
  twice := by intro v; simp [applyDevice, rom_twice]
  keeps := by intro v; rfl
  stable := by intro v; rfl

theorem execute_self {hs : s ≤ t+1} (choice : Selector c) (hp : s+c ≤ p)
    (ops : Tag c → Letter hs p A) (xs : List (Tag c)) (i : Tag c)
    (z w scratch : Bool) (tape : Tape t) (b : Body p A)
    (hd : xs.Nodup) (hi : i ∈ xs) (pick : choice s (front hs tape) = some i)
    (hop : ops i = romLetter hs (install p (onehot choice)) w) :
    execute (install p (onehot choice)) ops xs (z,tape,scratch,b) =
    (z,tape,scratch, if w then raw (install p (onehot choice)) b else b) := by
  rw [execute_select choice hp _ _ _ _ i hd hi pick, hop]
  cases w <;> rfl


-- Relabel the scratch-output port separately for every opcode.  The remaining
-- address scratch can be modified by an old local letter, as above. A physical
-- scatter is one SWAP with one of the other 62 permanent bank positions.
abbrev Bank (A : Type) := (Fin 62 → Bool) × A
abbrev Rig (t p : Nat) (A : Type) := Bool × Device t p (Bank A)

def wire (i : Option (Fin 62)) (v : Rig t p A) : Rig t p A :=
  match i with
  | none => v
  | some k =>
    let bank := v.2.2.2.2.1
    (bank k, v.2.1, v.2.2.1, v.2.2.2.1,
       (fun j => if j = k then v.1 else bank j), v.2.2.2.2.2)

theorem wire_twice (i : Option (Fin 62)) (v : Rig t p A) :
    wire i (wire i v) = v := by
  cases i with
  | none => rfl
  | some k =>
    rcases v with ⟨z, tape, u, cells, bank, aux⟩
    have hh : (fun j => if j = k then bank k else if j = k then z else bank j) = bank := by
      funext j
      by_cases h : j = k <;> simp [h]
    simp only [wire, hh]
    rfl

@[simp] theorem wire_tape (i : Option (Fin 62)) (v : Rig t p A) :
    (wire i v).2.1 = v.2.1 := by cases i <;> rfl

structure Route (hs : s ≤ t+1) (p : Nat) (A : Type) where
  spare : Option (Fin 62)
  letter : Letter hs p (Bank A)

def Route.effect {hs : s ≤ t+1} (r : Route hs p A) (v : Rig t p A) : Rig t p A :=
  let q := wire r.spare v
  wire r.spare (q.1, r.letter.result q.2)

theorem Route.keeps {hs : s ≤ t+1} (r : Route hs p A) (v : Rig t p A) :
    front hs (r.effect v).2.1 = front hs v.2.1 := by
  simp only [Route.effect, wire_tape, Letter.result_keeps]

def routedOffer {hs : s ≤ t+1} (β : Site p → Bool) (tag : Tag c)
    (r : Route hs p A) (v : Rig t p A) : Rig t p A :=
  wire r.spare (offer β tag r.letter (wire r.spare v))

theorem routedOffer_eq {hs : s ≤ t+1} (table : Key c → Bool) (tag : Tag c)
    (hp : s+c ≤ p) (r : Route hs p A) (v : Rig t p A) :
    routedOffer (install p table) tag r v =
    if table (activeKey hs tag v.2.1) then r.effect v else v := by
  unfold routedOffer
  have h := offer_eq table tag hp r.letter (wire r.spare v).1 (wire r.spare v).2
  simp only [wire_tape] at h
  rw [h]
  split
  · rfl
  · exact wire_twice _ _

def routed {hs : s ≤ t+1} (β : Site p → Bool) (ops : Tag c → Route hs p A) :
    List (Tag c) → Rig t p A → Rig t p A
  | [], v => v
  | i :: xs, v => routed β ops xs (routedOffer β i (ops i) v)

theorem routed_skip {hs : s ≤ t+1} (choice : Selector c) (hp : s+c ≤ p)
    (ops : Tag c → Route hs p A) (xs : List (Tag c)) (v : Rig t p A)
    (hn : ∀ tag ∈ xs, choice s (front hs v.2.1) ≠ some tag) :
    routed (install p (onehot choice)) ops xs v = v := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [routed, routedOffer_eq _ _ hp]
    have h : onehot choice (activeKey hs i v.2.1) ≠ true :=
      fun e => hn i (by simp) ((match_bit choice hs v.2.1 i).mp e)
    rw [ite_eq_right h]
    exact ih fun j hj => hn j (by simp [hj])

theorem routed_select {hs : s ≤ t+1} (choice : Selector c) (hp : s+c ≤ p)
    (ops : Tag c → Route hs p A) (xs : List (Tag c)) (v : Rig t p A) (i : Tag c)
    (hd : xs.Nodup) (hi : i ∈ xs)
    (pick : choice s (front hs v.2.1) = some i) :
    routed (install p (onehot choice)) ops xs v = (ops i).effect v := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
    rw [routed, routedOffer_eq _ _ hp]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left ((match_bit choice hs v.2.1 i).mpr pick)]
      apply routed_skip choice hp
      intro k hk
      rw [Route.keeps, pick]
      intro eq
      exact hj ((Option.some.inj eq).symm ▸ hk)
    · have hm : onehot choice (activeKey hs j v.2.1) ≠ true := by
        intro e
        have e' := (match_bit choice hs v.2.1 j).mp e
        rw [pick] at e'
        exact he (Option.some.inj e')
      rw [ite_eq_right hm]
      exact ih hd ((List.mem_cons.mp hi).resolve_left he)

#print axioms ClockROM.wire_twice
#print axioms ClockROM.routedOffer_eq
#print axioms ClockROM.routed_skip
#print axioms ClockROM.routed_select
#print axioms ClockROM.borrowed_eq
#print axioms ClockROM.port_swap
#print axioms ClockROM.tapeQuery_eq
#print axioms ClockROM.atDigit_eval
#print axioms ClockROM.walk_eq
#print axioms ClockROM.guard_installed
#print axioms ClockROM.locations_inj
#print axioms ClockROM.install_lookup
#print axioms ClockROM.query_independent
#print axioms ClockROM.realWalk_eq
#print axioms ClockROM.realQuery_eq
#print axioms ClockROM.realGuard_eq
#print axioms ClockROM.realSelf
#print axioms ClockROM.offer_eq
#print axioms ClockROM.execute_skip
#print axioms ClockROM.execute_select
#print axioms ClockROM.execute_self

end ClockROM
