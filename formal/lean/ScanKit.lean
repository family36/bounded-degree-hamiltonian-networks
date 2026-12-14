import Test
import Invariant

/- Uniform cost bookkeeping for finite-state readers of addresses.
   The work-bit bound B does not include the scan position. -/
namespace ReturnFocus.ScanKit
open ClockCycle
open ReturnFocus Locality Invariant
open scoped Classical
variable {n a B C R L : Nat} {X : Type} {f g : State n → Bool}

def Cheap (B : Nat) (f : State n → Bool) := Test B ((n+2)^B) f

theorem Cheap.raise (hf : Cheap B f) (h : B ≤ C) : Cheap C f :=
  Test.monotone hf h (Nat.pow_le_pow_right (by omega) h)

theorem Cheap.congr (hf : Cheap B f) (h : ∀ x, f x = g x) : Cheap B g :=
  funext h ▸ hf

theorem pair_bound (n B C : Nat) : (n+2)^B+(n+2)^C ≤ (n+2)^(B+C+1) := by
  have h1 := Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_add_right B C)
  have h2 := Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_add_left C B)
  rw [Nat.pow_succ]
  exact Nat.le_trans (by omega : (n+2)^B+(n+2)^C ≤ (n+2)^(B+C)*2)
    (Nat.mul_le_mul_left _ (by omega))

theorem Cheap.merge (hf : Cheap B f) (hg : Cheap C g) (op : Bool → Bool → Bool) :
    Cheap (B+C+1) (fun x => op (f x) (g x)) :=
  (Test.binary hf hg op).monotone (by omega) (pair_bound n B C)

theorem Cheap.neg (hf : Cheap B f) : Cheap B (fun x => !(f x)) := Test.not hf

theorem Cheap.split {d : State n → Bool} {D : Nat} (hd : Cheap D d)
    (hf : Cheap B f) (hg : Cheap C g) :
    Cheap ((D+B+1)+(D+C+1)+1) (fun x => if d x then f x else g x) :=
  ((hd.merge hf (· && ·)).merge (hd.neg.merge hg (· && ·)) (· || ·)).congr
    (fun x => by cases d x <;> simp)

theorem fix (n B : Nat) (v : Bool) : Cheap B (fun _ : State n => v) := constant v

theorem variable_bit (i : Fin n) : Cheap 1 (fun x => x i) :=
  (read i).monotone (by decide) (by simp)

theorem plus_two (n B : Nat) : (n+2)^B+2 ≤ (n+2)^(B+2) := by
  have h : 1 ≤ (n+2)^B := Nat.pow_pos (by omega)
  have h1 := Nat.mul_le_mul_left ((n+2)^B)
    (Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 2)
  rw [Nat.pow_add]
  exact Nat.le_trans (by omega : (n+2)^B+2 ≤ (n+2)^B*2^2) h1

theorem substitute {m : Nat} (d : Fin n) (c : Decoder.Codec X R)
    (A : Decoder.Scan m X) (hL : A.tape.length ≤ (n+2)^C)
    {v : Fin m → State n → Bool} (hv : ∀ j, Cheap B (v j))
    (hf : ∀ x, Decoder.answer A (fun j => v j x) = f x) :
    Cheap (R+C+B+2) f := by
  have h := compose d c A (R:=B) (L:=(n+2)^B) hv hf
  apply h.monotone (by omega)
  have hh := Nat.mul_le_mul hL (plus_two n B)
  rw [← Nat.pow_add] at hh
  exact Nat.le_trans hh (Nat.pow_le_pow_right (by omega) (by omega))

def Labels (B a : Nat) (name : Fin (2^(Hierarchy.s a)) → Op) :=
  ∀ g : Op, Cheap B (fun x => decide (name (num x) = g))

theorem upper (a B : Nat) :
    (Hierarchy.s a+2)^B + 3 ≤ 2^((2*B+2)*(2*a+1)) := by
  let n := Hierarchy.s a
  have h : 2 ≤ n := by
    have h1 : 0 < 3^a := Nat.pow_pos (by decide)
    unfold n Hierarchy.s; omega
  have hx : (n+2)^B + 3 ≤ (n+2)^(B+1) := by
    have hl : 1 ≤ (n+2)^B := Nat.pow_pos (by omega)
    have hq : 4 ≤ n+2 := by omega
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : (n+2)^B+3 ≤ (n+2)^B*4) (Nat.mul_le_mul_left _ hq)
  have hz : n+2 ≤ 2^(2*a+1+1) := by
    have hl : n ≤ 2^(2*a+1) := Hierarchy.clock_bits a
    rw [Nat.pow_succ]
    omega
  have ht := Nat.pow_le_pow_left hz (B+1)
  rw [← Nat.pow_mul] at ht
  apply Nat.le_trans (Nat.le_trans hx ht)
  apply Nat.pow_le_pow_right (by decide)
  rw [show 2*B+2=2*(B+1) by omega,Nat.mul_comm (2*(B+1)),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem simple {name : Fin (2^(Hierarchy.s a)) → Op} (h : Labels B a name) :
    Simple (3*B+2) a name := by
  intro op
  obtain ⟨A,ha,he⟩ := h op
  let q := (2*B+2)*(2*a+1)
  have hq : A.tape.length + 3 ≤ 2^q :=
    Nat.le_trans (Nat.add_le_add_right ha 3) (upper a B)
  have hg : q+B ≤ (3*B+2)*(2*a+1) := by
    have hp := Nat.mul_le_mul_left B (show 1 ≤ 2*a+1 by omega)
    rw [show 3*B+2 = 2*B+2+B by omega,Nat.add_mul (2*B+2)]
    rw [Nat.mul_one] at hp
    exact Nat.add_le_add_left hp _
  refine ⟨q+B,q,hg,by omega,Decoder.program q (codec B) A,
    Decoder.entry q (codec B) A,Decoder.sink q (codec B) A true,?_⟩
  intro i
  rw [Decoder.accepts _ _ _ hq,he]
  simp only [num_binary,decide_eq_true_eq]

#print axioms Cheap.merge
#print axioms Cheap.split
#print axioms substitute
#print axioms upper
#print axioms simple
end ReturnFocus.ScanKit
