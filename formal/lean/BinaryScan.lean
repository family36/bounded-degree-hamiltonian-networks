import Test

/- Arithmetic on virtual little-endian fields.
   All source bits have independent read schedules on the same input.
   The cost accounts for resetting and reusing the source workspace. -/
namespace ReturnFocus.BinaryScan
open ClockCycle
open ReturnFocus.ScanKit
open ReturnFocus.Decoder

variable {n d k j L R : Nat} {u v : State n → Nat}

def bit (u j : Nat) : Bool := (u / 2^j) % 2 == 1

def Bits (d R L : Nat) (u : State n → Nat) : Prop :=
  ∀ j < d, Test R L (fun x => bit (u x) j)

def Fits (d : Nat) (u : State n → Nat) : Prop := ∀ x, u x < 2^d

def size (d L : Nat) : Nat := (4*d+2)*(L+2)

/- Read, narrow and route fields. No scan overhead. -/

theorem bit_high (a j : Nat) (ha : a < 2^j) : bit a j = false := by
  simp [bit,Nat.div_eq_of_lt ha]

theorem bit_div (a k j : Nat) : bit (a / 2^k) j = bit a (k+j) := by
  simp only [bit,Nat.div_div_eq_div_mul,Nat.pow_add]

theorem bit_succ (a j : Nat) : bit a (j+1) = bit (a/2) j := by
  rw [Nat.add_comm, ← bit_div]

theorem bit_mod (a d j : Nat) (hj : j < d) : bit (a % 2^d) j = bit a j := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ d by omega)
  rw [hk,Nat.add_assoc,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  simp only [bit,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

theorem bit_mul (a k j : Nat) :
    bit (a * 2^k) j = if j < k then false else bit a (j-k) := by
  split
  next h =>
    rw [← bit_mod _ _ _ h, Nat.mul_mod_left]
    simp [bit]
  next h =>
    conv => rhs; arg 1; rw [← Nat.mul_div_cancel a (Nat.two_pow_pos k)]
    rw [bit_div,Nat.add_sub_of_le (by omega)]

theorem bit_clock (x : State n) (i : Fin n) : bit (ClockCycle.value n x) i.val = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [ClockCycle.value,Fin.val_zero,bit,Nat.pow_zero,Nat.div_one]
      cases x 0 <;> simp <;> omega
    | succ j =>
      rw [Fin.val_succ,bit_succ,ClockCycle.value]
      have eq (q : Nat) : (2*q + (if x 0 then 1 else 0)) / 2 = q := by
        split <;> omega
      rw [eq]; exact ih _ j

theorem Bits.monotone {k U V : Nat} (h : Bits d R L u)
    (hk : k ≤ d) (hr : R ≤ U) (hl : L ≤ V) : Bits k U V u :=
  fun j hj => (h j (by omega)).monotone hr hl

theorem Bits.extend {k : Nat} (h : Bits d R L u) (hu : Fits d u) :
    Bits k R L u := by
  intro j hj
  by_cases e : j < d
  · exact h j e
  · have eq : (fun x => bit (u x) j) = (fun _ => false) :=
      funext fun x => bit_high _ _ (Nat.lt_of_lt_of_le (hu x)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [eq]; exact constant false

theorem Bits.div {h : Nat} (hu : Bits d R L u) (hk : h+k ≤ d) :
    Bits k R L (fun x => u x / 2^h) := by
  intro j hj
  simp only [bit_div]
  exact hu _ (by omega)

theorem Bits.mod (hu : Bits d R L u) (hk : k ≤ d) :
    Bits k R L (fun x => u x % 2^k) := by
  intro j hj
  simp only [bit_mod _ _ _ hj]
  exact hu _ (by omega)

theorem Bits.field {h : Nat} (hu : Bits d R L u) (hk : h+k ≤ d) :
    Bits k R L (fun x => u x / 2^h % 2^k) :=
  (hu.div hk).mod (Nat.le_refl _)

theorem Bits.mul (hu : Bits d R L u) (k : Nat) :
    Bits (d+k) R L (fun x => u x * 2^k) := by
  intro j hj
  simp only [bit_mul]
  by_cases h : j < k
  · simp only [ite_eq_left h]; exact constant false
  · simp only [ite_eq_right h]; exact hu _ (by omega)

theorem clock (n : Nat) : Bits n 1 1 (ClockCycle.value n) := by
  intro j hj
  have eq : (fun x => bit (ClockCycle.value n x) j) = (fun x => x ⟨j,hj⟩) :=
    funext fun x => bit_clock x ⟨j,hj⟩
  rw [eq]; exact read _

theorem field (n h k : Nat) :
    Bits k 1 1 (fun x => ClockCycle.value n x / 2^h % 2^k) :=
  ((clock n).extend (k:=h+k) (ClockCycle.value_lt n)).field (Nat.le_refl _)

theorem const (a : Nat) : Bits d R L (fun _ : State n => a) :=
  fun j _ => constant (bit a j)

/- Carry and borrow at an arbitrary binary cut. -/

private theorem div_add (a b m : Nat) (hm : 0 < m) :
    (a+b)/m = a/m + b/m + (decide (m ≤ a%m + b%m)).toNat := by
  have aa := Nat.mod_add_div a m
  have ab := Nat.mod_add_div b m
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm m] at aa ab
    simp only [Nat.add_mul]
    by_cases h : m ≤ a%m + b%m <;> simp [h] <;> omega
  · rw [Nat.mul_comm m] at aa ab
    simp only [Nat.add_mul]
    by_cases h : m ≤ a%m + b%m <;> simp [h] <;> omega

private theorem div_sub (a b m : Nat) (hm : 0 < m) (h : b ≤ a) :
    a/m = (a-b)/m + b/m + (decide (a%m < b%m)).toNat := by
  have aa := Nat.mod_add_div a m
  have ab := Nat.mod_add_div b m
  have asub := Nat.mod_add_div (a-b) m
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  have hs := Nat.mod_lt (a-b) hm
  rcases Nat.lt_trichotomy (a/m)
      ((a-b)/m + b/m + (decide (a%m < b%m)).toNat) with hl|he|hg
  · have e := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hl)
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at e
    by_cases hc : a%m < b%m <;> simp [hc] at e <;> omega
  · exact he
  · have e := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hg)
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at e
    by_cases hc : a%m < b%m <;> simp [hc] at e <;> omega

private theorem parity (a b : Nat) (z : Bool) :
    ((a+b+z.toNat)%2 == 1) = ((a%2 == 1) ^^ (b%2 == 1) ^^ z) := by
  apply Bool.eq_iff_iff.mpr
  cases z <;> cases ha : (a%2 == 1) <;> cases hb : (b%2 == 1) <;>
    simp at ha hb ⊢ <;> omega

theorem bit_add (a b j : Nat) :
    bit (a+b) j = (bit a j ^^ bit b j ^^ decide (2^j ≤ a%2^j + b%2^j)) := by
  simp only [bit,div_add _ _ _ (Nat.two_pow_pos j),parity]

theorem bit_sub (a b j : Nat) :
    bit (a-b) j = ((bit a j ^^ bit b j ^^ decide (a%2^j < b%2^j)) &&
      !decide (a < b)) := by
  by_cases h : a < b
  · simp [h,Nat.sub_eq_zero_of_le (Nat.le_of_lt h),bit]
  · have t : bit a j = (bit (a-b) j ^^ bit b j ^^ decide (a%2^j < b%2^j)) := by
      unfold bit
      rw [div_sub a b _ (Nat.two_pow_pos j) (by omega), parity]
    rw [t]
    cases bit (a-b) j <;> cases bit b j <;> cases decide (a%2^j < b%2^j) <;>
      simp [h]

/- The conceptual input tape is two d-bit fields, not extra memory. -/

def fields (d : Nat) (u v : State n → Nat) (i : Fin (d+d)) : State n → Bool :=
  Fin.addCases (motive:=fun _ => State n → Bool)
    (fun j x => bit (u x) j.val) (fun j x => bit (v x) j.val) i

theorem fields_read (hu : Bits d R L u) (hv : Bits d R L v) (i : Fin (d+d)) :
    Test R L (fields d u v i) := by
  cases i using Fin.addCases with
  | left j => rw [fields,Fin.addCases_left]; exact hu _ j.isLt
  | right j => rw [fields,Fin.addCases_right]; exact hv _ j.isLt

theorem ofFn_value {m : Nat} (x : State m) (w : Fin k → Fin m) (a : Nat)
    (hw : ∀ j, x (w j) = bit a j.val) :
    Decoder.value x (List.ofFn w) = a%2^k := by
  induction k generalizing a with
  | zero => simp [Decoder.value,Nat.mod_one]
  | succ k ih =>
    rw [List.ofFn_succ, Decoder.value, hw, ih _ (a/2) (fun j => by
      rw [hw,Fin.val_succ,bit_succ]), Nat.pow_succ',Nat.mod_mul]
    have e : (bit a 0).toNat = a%2 := by
      cases he : bit a 0 <;> simp [bit] at he ⊢ <;> omega
    rw [Fin.val_zero,e]

def pairs (h : k ≤ d) : List (Fin (d+d) × Fin (d+d)) :=
  List.ofFn (fun j : Fin k => ((j.castLE h).castAdd d, (j.castLE h).natAdd d))

theorem pairs_length (h : k ≤ d) : (pairs h).length = k := List.length_ofFn

private theorem ripple_fields (z : Bool) (h : k ≤ d) (x : State n) :
    answer (ripple z false (pairs h)) (fun i => fields d u v i x) =
    if z then decide (u x % 2^k < v x % 2^k)
    else decide (2^k ≤ u x % 2^k + v x % 2^k) := by
  have a : Decoder.value (fun i => fields d u v i x) ((pairs h).map Prod.fst) =
      u x % 2^k := by
    rw [pairs,List.map_ofFn]
    apply ofFn_value
    intro j
    simp only [Function.comp_apply,fields,Fin.addCases_left,Fin.val_castLE]
  have b : Decoder.value (fun i => fields d u v i x) ((pairs h).map Prod.snd) =
      v x % 2^k := by
    rw [pairs,List.map_ofFn]
    apply ofFn_value
    intro j
    simp only [Function.comp_apply,fields,Fin.addCases_right,Fin.val_castLE]
  apply Bool.eq_iff_iff.mpr
  rw [ripple_ok,a,b,pairs_length]
  cases z <;> simp

/- Two more reads recover an output digit without adding a register. -/

private def digit (z : Bool) (hj : j < d) : Scan (d+d) (Bool × Bool) :=
  let A := ripple z false (pairs (Nat.le_of_lt hj))
  let i : Fin d := ⟨j,hj⟩
  ⟨A.init, A.tape ++ [⟨i.castAdd d, fun w b => (b,w.2)⟩,
     ⟨i.natAdd d, fun w b => (false,w.1 ^^ b ^^ w.2)⟩],Prod.snd⟩

private theorem digit_length (z : Bool) (hj : j < d) :
    (digit z hj).tape.length = 2*j+2 := by
  simp only [digit,List.length_append,List.length_cons,List.length_nil,
    ripple_length,pairs_length]

private theorem digit_ok (z : Bool) (hj : j < d) (x : State n) :
    answer (digit z hj) (fun i => fields d u v i x) =
      (bit (u x) j ^^ bit (v x) j ^^
        (if z then decide (u x % 2^j < v x % 2^j)
         else decide (2^j ≤ u x % 2^j + v x % 2^j))) := by
  rw [← ripple_fields (u:=u) (v:=v) z (Nat.le_of_lt hj) x]
  simp only [answer,digit,Decoder.run_append,Decoder.run,fields,
    Fin.addCases_left,Fin.addCases_right]
  rfl

private def c2 : Codec (Bool × Bool) 2 := Decoder.product bitCodec bitCodec

theorem lt (e : Fin n) (hu : Bits d R L u) (hv : Bits d R L v)
    (fu : Fits d u) (fv : Fits d v) :
    Test (2+R) (size d L) (fun x => decide (u x < v x)) := by
  let A := ripple true false (pairs (Nat.le_refl d))
  have h (x : State n) : answer A (fun i => fields d u v i x) = decide (u x < v x) := by
    simp [A,ripple_fields,Nat.mod_eq_of_lt (fu x),Nat.mod_eq_of_lt (fv x)]
  apply (compose e c2 A (fields_read hu hv) h).monotone (Nat.le_refl _)
  apply Nat.mul_le_mul_right
  simp only [A,ripple_length,pairs_length]
  omega

theorem add (e : Fin n) (hu : Bits d R L u) (hv : Bits d R L v) :
    Bits d (2+R) (size d L) (fun x => u x + v x) := by
  intro j hj
  have h (x : State n) : answer (digit false hj) (fun i => fields d u v i x) =
      bit (u x + v x) j := by
    rw [digit_ok,bit_add]; rfl
  apply (compose e c2 (digit false hj) (fields_read hu hv) h).monotone (Nat.le_refl _)
  apply Nat.mul_le_mul_right
  rw [digit_length]
  omega

theorem sub (e : Fin n) (hu : Bits d R L u) (hv : Bits d R L v)
    (fu : Fits d u) (fv : Fits d v) :
    Bits d (4+R) (size d L) (fun x => u x - v x) := by
  intro j hj
  let A := combine (fun a b => a && !b)
    (digit true hj) (ripple true false (pairs (Nat.le_refl d)))
  have h (x : State n) : answer A (fun i => fields d u v i x) = bit (u x - v x) j := by
    simp [A,combine_ok,digit_ok,ripple_fields,bit_sub,
      Nat.mod_eq_of_lt (fu x),Nat.mod_eq_of_lt (fv x)]
  apply (compose e (Decoder.product c2 c2) A (fields_read hu hv) h).monotone (Nat.le_refl _)
  apply Nat.mul_le_mul_right
  simp only [A,combine_length,digit_length,ripple_length,pairs_length]
  omega

/- A complete addition, including its final carry, needs no extra reads
   beyond the same stated bound: the (d+1)st input bits are zero. -/

theorem add_full (e : Fin n) (hu : Bits d R L u) (hv : Bits d R L v)
    (fu : Fits d u) (fv : Fits d v) :
    Bits (d+1) (2+R) (size d L) (fun x => u x + v x) := by
  intro j hj
  have h (x : State n) : answer (digit false hj) (fun i => fields (d+1) u v i x) =
      bit (u x + v x) j := by
    rw [digit_ok,bit_add]; rfl
  apply (compose e c2 (digit false hj)
    (fields_read (hu.extend fu) (hv.extend fv)) h).monotone (Nat.le_refl _)
  apply Nat.mul_le_mul_right
  rw [digit_length]
  omega

theorem Fits.weaken (hu : Fits d u) (hd : d ≤ k) : Fits k u :=
  fun x => Nat.lt_of_lt_of_le (hu x) (Nat.pow_le_pow_right (by decide) hd)

theorem Fits.add (hu : Fits d u) (hv : Fits d v) :
    Fits (d+1) (fun x => u x + v x) := by
  intro x
  have ha := hu x
  have hb := hv x
  change u x + v x < 2^(d+1)
  rw [Nat.pow_succ]
  omega

theorem Fits.sub (hu : Fits d u) (v : State n → Nat) :
    Fits d (fun x => u x - v x) :=
  fun x => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hu x)

theorem Fits.mul (hu : Fits d u) (k : Nat) : Fits (d+k) (fun x => u x * 2^k) := by
  intro x
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (hu x) (Nat.two_pow_pos k)

theorem Fits.div {h : Nat} (hu : Fits d u) (hd : d ≤ h+k) :
    Fits k (fun x => u x / 2^h) := by
  intro x
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr
  rw [← Nat.pow_add,Nat.add_comm]
  exact hu.weaken hd x

theorem fits_mod (u : State n → Nat) (d : Nat) : Fits d (fun x => u x % 2^d) :=
  fun _ => Nat.mod_lt _ (Nat.two_pow_pos d)

theorem size_bound {C : Nat} (hd : d ≤ (n+2)^C) :
    size d ((n+2)^R) ≤ (n+2)^(R+C+5) := by
  have hc : 1 ≤ (n+2)^C := Nat.pow_pos (by omega)
  have hr : 1 ≤ (n+2)^R := Nat.pow_pos (by omega)
  have first : 4*d + 2 ≤ (n+2)^C * (n+2)^3 :=
    Nat.le_trans (by omega : 4*d + 2 ≤ (n+2)^C * 2^3)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have second : (n+2)^R + 2 ≤ (n+2)^R * (n+2)^2 :=
    Nat.le_trans (by omega : (n+2)^R + 2 ≤ (n+2)^R * 2^2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have h := Nat.mul_le_mul first second
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,show C+3+(R+2)=R+C+5 by omega] at h
  exact h

#print axioms clock
#print axioms field
#print axioms Bits.mul
#print axioms Bits.div
#print axioms Bits.mod
#print axioms lt
#print axioms add
#print axioms add_full
#print axioms sub
#print axioms size_bound

end ReturnFocus.BinaryScan
