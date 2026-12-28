import D300Scan
import BinaryScan

/-!
Four signed summands and an arbitrary constant. Complement each
negative stream. The adjusted comparison with a constant is a test
of the final carry of five nonnegative streams. This also works if
the original sum does not fit in the signed range of the given width.
-/
namespace ReturnFocus.D300Formula
open ClockCycle
open Formula (Bits)
open BinaryScan (bit)

variable {n t L : Nat}

def digits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => digits f j + 2^j * (f j).toNat

theorem digits_bit (a l : Nat) : digits (bit a) l = a % 2^l := by
  induction l with
  | zero => simp [digits,Nat.mod_one]
  | succ l ih =>
    have h : (bit a l).toNat = (a / 2^l) % 2 := by
      cases h : bit a l <;> simp [bit] at h ⊢ <;> omega
    rw [digits,ih,Nat.pow_succ,Nat.mod_mul,h]

theorem digits_complement (f : Nat → Bool) (l : Nat) :
    digits (fun j => !(f j)) l + digits f l + 1 = 2^l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [digits,digits,Nat.pow_succ]
    cases h : f l <;> simp <;> omega

def column (y : Bits 4) (b : Bool) : Nat :=
  (y 0).toNat + (y 1).toNat + (y 2).toNat + (y 3).toNat + b.toNat

def carry (y : Bits 4) (b : Bool) (u : Fin 5) : Fin 5 :=
  ⟨(u.val + column y b) / 2,by
    have h (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
    unfold column
    have := h (y 0)
    have := h (y 1)
    have := h (y 2)
    have := h (y 3)
    have := h b
    omega⟩

/-- At the last address w, return a Boolean comparison with the fixed
    carry threshold k in place of the outgoing carry. -/
def compareStep (w k : Nat) (c : Nat → Bool) (j : Nat) (y : Bits 4) (u : Fin 5) : Fin 5 :=
  if j = w then (if (carry y (c j) u).val < k then 1 else 0) else carry y (c j) u

def partialSum (f : Nat → Bits 4) (c : Nat → Bool) (l : Nat) : Nat :=
  digits (fun j => f j 0) l + digits (fun j => f j 1) l +
  digits (fun j => f j 2) l + digits (fun j => f j 3) l + digits c l

theorem partialSum_succ (f : Nat → Bits 4) (c : Nat → Bool) (l : Nat) :
    partialSum f c (l+1) / 2^(l+1) =
      (partialSum f c l / 2^l + column (f l) (c l)) / 2 := by
  have hs : partialSum f c (l+1) = partialSum f c l + 2^l * column (f l) (c l) := by
    simp only [partialSum,digits,column,Nat.mul_add]
    omega
  rw [hs,Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos l)]

def comparison (w k : Nat) (c : Nat → Bool) (f : Nat → Fin 4 → Bits n → Bool)
    (j : Nat) (x : Bits n) := compareStep w k c j (fun i => f j i x)

theorem carry_prefix (w k : Nat) (c : Nat → Bool) (f : Nat → Fin 4 → Bits n → Bool)
    (x : Bits n) {l : Nat} (hl : l ≤ w) :
    (walk (comparison w k c f) x 0 l 0).val =
      partialSum (fun j i => f j i x) c l / 2^l := by
  induction l with
  | zero => simp [walk,partialSum,digits]
  | succ l ih =>
    rw [walk,Nat.zero_add,comparison,compareStep,ite_eq_right (by omega),partialSum_succ]
    simp only [carry,ih (by omega)]

theorem comparison_ok (w k : Nat) (c : Nat → Bool) (f : Nat → Fin 4 → Bits n → Bool)
    (x : Bits n) :
    walk (comparison w k c f) x 0 (w+1) 0 = 1 ↔
      partialSum (fun j i => f j i x) c (w+1) < 2^(w+1) * k := by
  rw [walk,Nat.zero_add,comparison,compareStep,ite_eq_left rfl,Nat.mul_comm,
    ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),partialSum_succ]
  simp only [carry,carry_prefix w k c f x (Nat.le_refl _)]
  split <;> simp_all

/-- The additional stream is constant. For threshold K > 0 its value
    is 2^L-1-((K-1) mod 2^L), with threshold on the final carry
    1+floor((K-1)/2^L). -/
theorem Reads.sum4_lt (ht : L ≤ 2^t) (f : Nat → Fin 4 → Bits n → Bool)
    (hf : ∀ j, j < L → ∀ i, Reads 0 (fun x => f j i x = true)) (K : Nat) :
    Reads (6+4*t) (fun x =>
      digits (fun j => f j 0 x) L + digits (fun j => f j 1 x) L +
      digits (fun j => f j 2 x) L + digits (fun j => f j 3 x) L < K) := by
  cases L with
  | zero => exact Reads.constant (0 < K)
  | succ w =>
    cases K with
    | zero => exact (Reads.constant False).congr (fun _ => by simp)
    | succ d =>
      let M := 2^(w+1)
      let a := M - 1 - d%M
      let k := d/M + 1
      have hM : 0 < M := Nat.two_pow_pos _
      have ha : a < M := by omega
      have hk : d+1+a = M*k := by
        have := Nat.mod_add_div d M
        have := Nat.mod_lt d hM
        unfold k
        rw [Nat.mul_add,Nat.mul_one]
        omega
      have hr := Reads.scan4 (q:=5) (by decide) ht f hf (compareStep w k (bit a)) 0 1
      apply hr.congr
      intro x
      apply (comparison_ok w k (bit a) f x).trans
      unfold partialSum
      rw [digits_bit,Nat.mod_eq_of_lt ha]
      change _ < M*k ↔ _
      rw [← hk]
      dsimp only
      omega

/-- Encode a signed summand by complementing its bits and transferring
    the corresponding fixed offset to the comparison threshold. -/
def signed (neg : Bool) (a : Nat) : Int := if neg then -(a : Int) else a

def offset (neg : Bool) (L : Nat) : Nat := if neg then 2^L-1 else 0

theorem convert_signed (a : Nat) (ha : a < 2^L) (neg : Bool) :
    (digits (fun j => if neg then !(bit a j) else bit a j) L : Int) =
      signed neg a + offset neg L := by
  have hc := digits_complement (bit a) L
  rw [digits_bit,Nat.mod_eq_of_lt ha] at hc
  cases neg <;> simp [signed,offset,digits_bit,Nat.mod_eq_of_lt ha] <;> omega

/-- No upper bound on the constant C or the total signed sum is needed.
    The only size bound is that each input stream fits in L bits. -/
theorem Reads.signed4 (ht : L ≤ 2^t) (f : Fin 4 → Bits n → Nat)
    (hb : ∀ i x, f i x < 2^L)
    (hf : ∀ j, j < L → ∀ i, Reads 0 (fun x => bit (f i x) j = true))
    (neg : Fin 4 → Bool) (C : Int) :
    Reads (6+4*t) (fun x =>
      signed (neg 0) (f 0 x) + signed (neg 1) (f 1 x) +
      signed (neg 2) (f 2 x) + signed (neg 3) (f 3 x) + C < 0) := by
  let g (j : Nat) (i : Fin 4) (x : Bits n) :=
    if neg i then !(bit (f i x) j) else bit (f i x) j
  have hg : ∀ j, j < L → ∀ i, Reads 0 (fun x => g j i x = true) := by
    intro j hj i
    unfold g
    cases h : neg i
    · exact hf j hj i
    · exact (hf j hj i).neg.congr (fun x => by cases bit (f i x) j <;> simp)
  let K : Int := (offset (neg 0) L : Int) + offset (neg 1) L +
    offset (neg 2) L + offset (neg 3) L - C
  apply (Reads.sum4_lt ht g hg K.toNat).congr
  intro x
  have hc (i) : (digits (fun j => g j i x) L : Int) =
      signed (neg i) (f i x) + offset (neg i) L := convert_signed _ (hb i x) _
  have := hc 0
  have := hc 1
  have := hc 2
  have := hc 3
  unfold K
  omega

#check digits_bit
#print axioms digits_bit
#check digits_complement
#print axioms digits_complement
#check partialSum_succ
#print axioms partialSum_succ
#check carry_prefix
#print axioms carry_prefix
#check comparison_ok
#print axioms comparison_ok
#check Reads.sum4_lt
#print axioms Reads.sum4_lt
#check convert_signed
#print axioms convert_signed
#check Reads.signed4
#print axioms Reads.signed4
end ReturnFocus.D300Formula
