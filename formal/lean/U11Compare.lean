import U11Walk
import D300Compare

/-!
Four signed summands and an arbitrary constant. Complement each
negative stream. The adjusted comparison with a constant is a test
of the final carry of five nonnegative streams. This also works if
the original sum does not fit in the signed range of the given width.
-/
namespace ReturnFocus.U11Formula
open ClockCycle
open Formula (Bits)
open BinaryScan (bit)

variable {n t L : Nat}

open D300Formula (digits digits_bit partialSum compareStep comparison_ok offset convert_signed)

/-- The additional stream is constant. For threshold K > 0 its value
    is 2^L-1-((K-1) mod 2^L), with threshold on the final carry
    1+floor((K-1)/2^L). -/
theorem Reads.sum4_lt (ht : L ≤ 2^t) (f : Nat → Fin 4 → Bits n → Bool)
    (hf : ∀ j, j < L → ∀ i, Reads 0 (fun x => f j i x = true)) (K : Nat) :
    Reads (6+U11Formula.g t) (fun x =>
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

/-- No upper bound on the constant C or the total signed sum is needed.
    The only size bound is that each input stream fits in L bits. -/
theorem Reads.signed4 (ht : L ≤ 2^t) (f : Fin 4 → Bits n → Nat)
    (hb : ∀ i x, f i x < 2^L)
    (hf : ∀ j, j < L → ∀ i, Reads 0 (fun x => bit (f i x) j = true))
    (neg : Fin 4 → Bool) (C : Int) :
    Reads (6+U11Formula.g t) (fun x =>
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

#check Reads.scan4
#print axioms Reads.scan4
#check digits_bit
#print axioms digits_bit
#check comparison_ok
#print axioms comparison_ok
#check convert_signed
#print axioms convert_signed
#check Reads.sum4_lt
#print axioms Reads.sum4_lt
#check signed
#print axioms signed
#check Reads.signed4
#print axioms Reads.signed4
end ReturnFocus.U11Formula
