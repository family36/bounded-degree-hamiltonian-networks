prelude
import Init.Data.List.Basic
import Init.Data.Option.Basic
import Init.Data.Nat.Basic
import Init.RCases
import Init.NotationExtra
import Init.ByCases
import Init.Data.AC

/-!
The simultaneous masked ring, over the four-letter alphabet {dead, live 0,1,2}.
Only Lean's Init is used. Each stored tap is an immutable Boolean parameter.
The proofs are symbolic in the odd size; no finite-width enumeration is used.
-/

namespace ReturnFocus.Ring

inductive T where
  | z | p | n
open T

def neg : T → T
  | z => z
  | p => n
  | n => p

def add : T → T → T
  | z, x => x
  | p, z => p
  | p, p => n
  | p, n => z
  | n, z => n
  | n, p => z
  | n, n => p

def sub (x y : T) := add x (neg y)

@[simp] theorem neg_neg (x : T) : neg (neg x) = x := by cases x <;> rfl
@[simp] theorem add_zero (x : T) : add x z = x := by cases x <;> rfl
@[simp] theorem sub_add (x y : T) : sub (add x y) y = x := by
  cases x <;> cases y <;> rfl
@[simp] theorem add_sub (x y : T) : add (sub x y) y = x := by
  cases x <;> cases y <;> rfl

/-- In characteristic three, x+(a+x)=(-x)+a. -/
theorem last_identity (x a : T) : add x (add a x) = add (neg x) a := by
  cases x <;> cases a <;> rfl

theorem sub_sum (x a b : T) : sub x (add a b) = add (sub x a) (neg b) := by
  cases x <;> cases a <;> cases b <;> rfl

structure Cell where
  tap : Bool
  sym : Option T

def val (c : Cell) : T := c.sym.getD z
def live (c : Cell) : Bool := c.sym.isSome
def active (c : Cell) : Bool := c.tap && live c
def mark (c : Cell) : Bool × Bool := (c.tap,live c)

def push (c : Cell) (y : T) : Cell :=
  if c.tap then ⟨c.tap, c.sym.map (fun x => add x y)⟩ else c
def pull (c : Cell) (y : T) : Cell :=
  if c.tap then ⟨c.tap, c.sym.map (fun x => sub x y)⟩ else c
def reflLast (ok : Bool) (c : Cell) : Cell :=
  if ok && c.tap then ⟨c.tap, c.sym.map neg⟩ else c

@[simp] theorem pull_push (c : Cell) (y : T) : pull (push c y) y = c := by
  rcases c with ⟨w,_|a⟩ <;> cases w <;> simp [pull,push]
@[simp] theorem push_pull (c : Cell) (y : T) : push (pull c y) y = c := by
  rcases c with ⟨w,_|a⟩ <;> cases w <;> simp [pull,push]
@[simp] theorem refl_refl (c : Cell) (b : Bool) :
    reflLast b (reflLast b c) = c := by
  rcases c with ⟨w,_|a⟩ <;> cases w <;> cases b <;> simp [reflLast]

@[simp] theorem push_mark (c : Cell) (y : T) : mark (push c y) = mark c := by
  rcases c with ⟨w,_|a⟩ <;> cases w <;> rfl
@[simp] theorem push_active (c : Cell) (y : T) : active (push c y) = active c := by
  rcases c with ⟨w,_|a⟩ <;> cases w <;> rfl

theorem pull_signal (c : Cell) (a b : T) :
    val (pull c (add a b)) =
      add (val (pull c a)) (if active c then neg b else z) := by
  rcases c with ⟨w,_|x⟩ <;> cases w <;>
    simp [pull,active,live,val,sub_sum]

theorem push_signal (c : Cell) (a : T) (ok : Bool) :
    push c (add a (if ok then val c else z)) = push (reflLast ok c) a := by
  rcases c with ⟨w,_|x⟩ <;> cases w <;> cases ok <;>
    simp [push,reflLast,val,last_identity]

def first (last : T) : List Cell → T
  | [] => last
  | a :: _ => val a

/-- One simultaneous update of all rows but the last. Also the increasing sweep. -/
def sweep (last : T) : List Cell → List Cell
  | [] => []
  | a :: xs => push a (first last xs) :: sweep last xs

/-- The decreasing sweep, subtracting the already restored right neighbor. -/
def unsweep (last : T) : List Cell → List Cell
  | [] => []
  | a :: xs =>
    let ys := unsweep last xs
    pull a (first last ys) :: ys

@[simp] theorem unsweep_sweep (b : T) (xs : List Cell) :
    unsweep b (sweep b xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sweep,unsweep,ih]

@[simp] theorem sweep_unsweep (b : T) (xs : List Cell) :
    sweep b (unsweep b xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sweep,unsweep,ih]

@[simp] theorem sweep_length (b : T) (xs : List Cell) :
    (sweep b xs).length = xs.length := by
  induction xs <;> simp_all [sweep]
@[simp] theorem unsweep_length (b : T) (xs : List Cell) :
    (unsweep b xs).length = xs.length := by
  induction xs <;> simp_all [unsweep]
@[simp] theorem sweep_marks (b : T) (xs : List Cell) :
    (sweep b xs).map mark = xs.map mark := by
  induction xs <;> simp_all [sweep]

def enabled : List Cell → Bool
  | [] => true
  | x :: xs => active x && enabled xs

@[simp] theorem sweep_enabled (b : T) (xs : List Cell) :
    enabled (sweep b xs) = enabled xs := by
  induction xs <;> simp_all [sweep,enabled]

/-- Boundary-to-first-symbol transfer of the inverse sweep. -/
def recover (xs : List Cell) (b : T) : T := first b (unsweep b xs)

theorem recover_cons (x : Cell) (xs : List Cell) (b : T) :
    recover (x :: xs) b = val (pull x (recover xs b)) := by rfl

def sign : Nat → T → T
  | 0, b => b
  | k+1, b => neg (sign k b)

theorem sign_even (k : Nat) (b : T) : sign (k+k) b = b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k.succ + k.succ = k+k+1+1 by rw [Nat.succ_add]; rfl]
    simp [sign,ih]

/-- A dead or disabled cell annihilates the incoming difference. -/
theorem transfer (xs : List Cell) (b : T) :
    recover xs b = add (recover xs z)
      (if enabled xs then sign xs.length b else z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [recover_cons,ih,pull_signal,recover_cons]
    cases hx : active x <;> cases hy : enabled xs <;>
      simp [enabled,hx,hy,sign,neg]

def alternating : List Cell → T
  | [] => z
  | a :: xs => sub (val a) (alternating xs)

theorem recover_live (xs : List Cell) (h : enabled xs = true) :
    recover xs z = alternating xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [enabled] at h
    rw [recover_cons,ih h.2]
    obtain ⟨h1,_⟩ := h
    rcases x with ⟨w,_|a⟩ <;> cases w <;>
      simp [active,live] at h1
    rfl

/-! A nonempty ring with the final position distinguished. -/
abbrev State := List Cell × Cell
def oddWidth (s : State) : Prop := ∃ k : Nat, s.1.length = k+k
def uncut (s : State) := enabled s.1 && active s.2
def pattern (s : State) := (s.1.map mark,mark s.2)

/-- The right-hand sides all use the input word. -/
def R (s : State) : State :=
  (sweep (val s.2) s.1, push s.2 (first (val s.2) s.1))

def B (s : State) : State := (sweep (val s.2) s.1, s.2)
def invB (s : State) : State := (unsweep (val s.2) s.1, s.2)
def N (s : State) : State := (s.1, reflLast (enabled s.1) s.2)

/-- A agrees with the alternating shear on all-live, enabled words.
    At cuts this version uses the decoder at boundary signal zero. -/
def A (s : State) : State := (s.1, push s.2 (recover s.1 z))
def invA (s : State) : State := (s.1, pull s.2 (recover s.1 z))
def invR (s : State) : State := invB (N (invA s))

@[simp] theorem L_B (s : State) : invB (B s) = s := by simp [invB,B]
@[simp] theorem R_B (s : State) : B (invB s) = s := by simp [invB,B]
@[simp] theorem L_A (s : State) : invA (A s) = s := by simp [invA,A]
@[simp] theorem R_A (s : State) : A (invA s) = s := by simp [invA,A]
@[simp] theorem N_twice (s : State) : N (N s) = s := by simp [N]

@[simp] theorem R_preserves_pattern (s : State) : pattern (R s) = pattern s := by
  simp [pattern,R]

@[simp] theorem R_preserves_guard (s : State) : uncut (R s) = uncut s := by
  simp [uncut,R]
@[simp] theorem B_preserves_guard (s : State) : uncut (B s) = uncut s := by
  simp [uncut,B]

@[simp] theorem R_length (s : State) : (R s).1.length = s.1.length := by
  simp [R]
@[simp] theorem invR_length (s : State) : (invR s).1.length = s.1.length := by
  simp [invR,invA,N,invB]

theorem recover_ring (xs : List Cell) (b : T) (h : ∃ k : Nat, xs.length = k+k) :
    first b xs =
      add (recover (sweep b xs) z) (if enabled (sweep b xs) then b else z) := by
  obtain ⟨k,hk⟩ := h
  have h₁ := transfer (sweep b xs) b
  rw [sweep_length,hk,sign_even] at h₁
  have h₂ : recover (sweep b xs) b = first b xs := by simp [recover]
  rw [h₂] at h₁
  exact h₁

/-- R = A ∘ N ∘ B, including all cut patterns and all masks. -/
theorem ring_ANB (s : State) (h : oddWidth s) : R s = A (N (B s)) := by
  change (sweep (val s.2) s.1, push s.2 (first (val s.2) s.1)) = _
  rw [recover_ring s.1 (val s.2) h, push_signal]
  rfl

/-- The explicit all-live identity used to isolate the exceptional negation. -/
theorem open_alternating (s : State) (h : oddWidth s) (hu : uncut s = true) :
    first (val s.2) s.1 =
      add (alternating (sweep (val s.2) s.1)) (val s.2) := by
  have en : enabled (sweep (val s.2) s.1) = true := by
    rw [sweep_enabled]
    simp [uncut] at hu
    exact hu.1
  rw [recover_ring s.1 (val s.2) h, recover_live _ en, en]
  rfl

theorem all_live_ANB (s : State) (h : oddWidth s) (hu : uncut s = true) :
    R s = ((B s).1, push (reflLast true s.2) (alternating (B s).1)) := by
  have en : enabled (B s).1 = true := by
    have g : uncut (B s) = true := by rw [B_preserves_guard,hu]
    simp only [uncut,Bool.and_eq_true] at g
    exact g.1
  rw [ring_ANB s h]
  unfold A N
  dsimp
  rw [recover_live _ en,en]
  rfl

/-- The inverse is two-sided for each fixed odd width. -/
theorem left_inverse (s : State) (h : oddWidth s) : invR (R s) = s := by
  rw [ring_ANB s h]
  simp [invR]

theorem right_inverse (s : State) (h : oddWidth s) : R (invR s) = s := by
  have h' : oddWidth (invR s) := by
    unfold oddWidth
    rw [invR_length]
    exact h
  rw [ring_ANB _ h']
  simp [invR]

theorem cut_N (s : State) (hcut : uncut s = false) : N s = s := by
  rcases s with ⟨xs,⟨w,_|x⟩⟩ <;> cases w <;> cases hv : enabled xs <;>
    simp [N,uncut,active,live,hv,reflLast] at *

/-- If there is a cut, no negation is needed in the inverse. -/
theorem cut_restore (s : State) (h : oddWidth s) (hcut : uncut s = false) :
    invB (invA (R s)) = s := by
  have hb : uncut (B s) = false := by rw [B_preserves_guard,hcut]
  rw [ring_ANB s h,cut_N _ hb,L_A,L_B]

/-- A zero right operand or an inactive target makes the edge ineffective. -/
theorem edge_fixed (c : Cell) (u : T) (h : active c = false ∨ u = z) :
    push c u = c := by
  rcases c with ⟨w,_|x⟩ <;> cases w <;>
    simp [active,live,push] at *
  rw [h,add_zero]

/-- Number cells from just after a chosen cut. Then the plain reverse sweep
    recovers all cells, for any size and any number of additional cuts. -/
theorem reverse_sweep_cut (s : State)
    (h : active s.2 = false ∨ first (val s.2) s.1 = z) :
    invB (R s) = s := by
  have eq : R s = B s := by unfold R B; rw [edge_fixed _ _ h]
  rw [eq,L_B]

/-- A special instruction between the two ordinary corrections isolates N.
    The first correction acts only on uncut words. The last correction is
    the inverse alternating shear there, or the cut recovery otherwise. -/
def before (s : State) : State := if uncut s then invB s else s
def after (s : State) : State := if uncut s then invA s else invB (invA s)

theorem isolate (s : State) (h : oddWidth s) : after (R (before s)) = N s := by
  cases hc : uncut s with
  | false =>
    rw [cut_N _ hc]
    simp [before,after,hc]
    exact cut_restore s h hc
  | true =>
    have hi : uncut (invB s) = true := by
      rw [← B_preserves_guard (invB s), R_B, hc]
    have hb : oddWidth (invB s) := by
      unfold oddWidth invB
      simpa only [unsweep_length,oddWidth] using h
    simp [before,after,hc,hi]
    rw [ring_ANB _ hb,R_B,L_A]

theorem odd_power (p : Nat) : ∃ k : Nat, 3^p = k+k+1 := by
  induction p with
  | zero => exact ⟨0,rfl⟩
  | succ p ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(k+k+k)+1,?_⟩
    rw [Nat.pow_succ,hk]
    simp only [Nat.mul_succ,Nat.mul_zero,Nat.zero_add,Nat.add_assoc]
    ac_rfl

theorem width_power (s : State) {p : Nat} (h : s.1.length + 1 = 3^p) : oddWidth s := by
  obtain ⟨k,hk⟩ := odd_power p
  rw [hk] at h
  exact ⟨k,Nat.succ.inj h⟩

theorem power_ring (s : State) {p : Nat} (h : s.1.length + 1 = 3^p) :
    R (invR s) = s ∧ invR (R s) = s ∧ after (R (before s)) = N s := by
  have ho := width_power s h
  exact ⟨right_inverse s ho,left_inverse s ho,isolate s ho⟩

/-! Relating the conditional negation to the binary gate in BASE. -/
def encode : Option T → Bool × Bool
  | none   => (false,false)
  | some z => (true,false)
  | some p => (false,true)
  | some n => (true,true)

def decode : Bool × Bool → Option T
  | (false,false) => none
  | (true,false) => some z
  | (false,true) => some p
  | (true,true) => some n

theorem decode_encode (x : Option T) : decode (encode x) = x := by
  cases x with
  | none => rfl
  | some a => cases a <;> rfl

theorem encode_decode (x : Bool × Bool) : encode (decode x) = x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def bitXor (a b : Bool) := if b then !a else a

theorem N_is_low_bit_flip (s : State) :
    (N s).1 = s.1 ∧ (N s).2.tap = s.2.tap ∧
    encode (N s).2.sym =
      (bitXor (encode s.2.sym).1
          ((enabled s.1 && s.2.tap) && (encode s.2.sym).2), (encode s.2.sym).2) := by
  rcases s with ⟨xs,⟨w,_|a⟩⟩
  · cases w <;> cases e : enabled xs <;> simp [N,reflLast,e,encode,bitXor]
  · cases a <;> cases w <;> cases e : enabled xs <;> simp [N,reflLast,e,encode,neg,bitXor]

/-- The whole corrected step acts exactly on the last low bit, never using
    this bit in the guard. Nothing is assumed about the tap values. -/
theorem isolated_gate (s : State) (h : oddWidth s) :
    let out := after (R (before s))
    out.1 = s.1 ∧ out.2.tap = s.2.tap ∧
    encode out.2.sym =
      (bitXor (encode s.2.sym).1
          ((enabled s.1 && s.2.tap) && (encode s.2.sym).2), (encode s.2.sym).2) := by
  rw [isolate s h]
  exact N_is_low_bit_flip s

/-! Fixed-tap fibers. No additional free tap bits are needed for reversibility. -/
abbrev Wiring := List Bool × Bool
def wiring (s : State) : Wiring := (s.1.map Cell.tap,s.2.tap)
abbrev Fiber (t : Wiring) := {s : State // wiring s = t}

@[simp] theorem push_tap (c : Cell) (v : T) : (push c v).tap = c.tap := by
  rcases c with ⟨w,x⟩
  cases w <;> rfl

@[simp] theorem sweep_taps (b : T) (xs : List Cell) :
    (sweep b xs).map Cell.tap = xs.map Cell.tap := by
  induction xs <;> simp_all [sweep]

@[simp] theorem R_wiring (s : State) : wiring (R s) = wiring s := by
  simp [R,wiring]

theorem tap_length (xs : List Cell) : (xs.map Cell.tap).length = xs.length := by
  induction xs <;> simp_all

theorem fiber_odd {t : Wiring} (h : ∃ k : Nat, t.1.length = k+k) (s : Fiber t) :
    oddWidth s.val := by
  rw [← s.property] at h
  simp only [wiring,tap_length] at h
  exact h

def forward {t : Wiring} (s : Fiber t) : Fiber t :=
  ⟨R s.val, (R_wiring s.val).trans s.property⟩

def backward {t : Wiring} (h : ∃ k : Nat, t.1.length = k+k) (s : Fiber t) : Fiber t :=
  ⟨invR s.val, by
    rw [← R_wiring (invR s.val),right_inverse _ (fiber_odd h s),s.property]⟩

theorem backward_forward {t : Wiring} (h : ∃ k : Nat, t.1.length = k+k) (s : Fiber t) :
    backward h (forward s) = s := by
  apply Subtype.ext
  exact left_inverse s.val (fiber_odd h s)

theorem forward_backward {t : Wiring} (h : ∃ k : Nat, t.1.length = k+k) (s : Fiber t) :
    forward (backward h s) = s := by
  apply Subtype.ext
  exact right_inverse s.val (fiber_odd h s)

theorem fixed_wiring_bijective (t : Wiring) (h : ∃ k : Nat, t.1.length = k+k) :
    (∀ x y : Fiber t, forward x = forward y → x = y) ∧
    (∀ y : Fiber t, ∃ x : Fiber t, forward x = y) := by
  constructor
  · intro x y he
    rw [← backward_forward h x,← backward_forward h y,he]
  · intro y
    exact ⟨backward h y,forward_backward h y⟩

#print axioms last_identity
#print axioms transfer
#print axioms R_preserves_pattern
#print axioms ring_ANB
#print axioms open_alternating
#print axioms all_live_ANB
#print axioms left_inverse
#print axioms right_inverse
#print axioms cut_restore
#print axioms reverse_sweep_cut
#print axioms isolate
#print axioms power_ring
#print axioms decode_encode
#print axioms encode_decode
#print axioms isolated_gate
#print axioms fixed_wiring_bijective

end ReturnFocus.Ring
