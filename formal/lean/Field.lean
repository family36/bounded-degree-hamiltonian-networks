import ScanKit
import BinaryScan

namespace ReturnFocus.ScanKit
open ClockCycle
open ReturnFocus BinaryScan
variable {n B C D j : Nat} {f g : State n → Nat}

def Field (B : Nat) (f : State n → Nat) := ∀ j, Cheap B (fun x => bit (f x) j)
def SmallNat (f : State n → Nat) := ∀ x, f x < 2^n

theorem Field.const (v : Nat) : Field B (fun _ : State n => v) :=
  fun _ => constant _

theorem Field.raise (hf : Field B f) (h : B ≤ C) : Field C f :=
  fun j => (hf j).raise h

theorem Field.congr (hf : Field B f) (h : ∀ x, f x = g x) : Field B g :=
  funext h ▸ hf

theorem Field.shift (hf : Field B f) (i : Nat) : Field B (fun x => f x / 2^i) :=
  fun j => (hf (i+j)).congr (fun x => (bit_div (f x) _ _).symm)

theorem Field.clip (hf : Field B f) (i : Nat) : Field B (fun x => f x % 2^i) := by
  intro j
  by_cases h : j < i
  · exact (hf j).congr (fun x => (bit_mod (f x) _ _ h).symm)
  · exact (fix n B false).congr (fun _ => (bit_high _ _
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))).symm)

theorem Field.mul (hf : Field B f) (i : Nat) : Field B (fun x => f x * 2^i) := by
  intro j
  by_cases h : j < i
  · exact (fix n B false).congr (fun x => by simp [bit_mul,h])
  · exact (hf (j-i)).congr (fun x => by simp [bit_mul,h])

theorem Field.mux {d : State n → Bool} (hd : Cheap D d)
    (hf : Field B f) (hg : Field C g) :
    Field ((D+B+1)+(D+C+1)+1) (fun x => if d x then f x else g x) := by
  intro j
  exact (hd.split (hf j) (hg j)).congr (fun x => by cases h : d x <;> simp [h])

theorem Field.bits (hf : Field B f) (d : Nat) : Bits d B ((n+2)^B) f :=
  fun j _ => hf j

theorem Field.of_bits {d : Nat} (h : Bits d B ((n+2)^B) f) (ff : Fits d f) :
    Field B f := fun j => h.extend (k:=j+1) ff j (Nat.lt_succ_self _)

theorem Field.clock (n : Nat) : Field 1 (ClockCycle.value n) :=
  Field.of_bits ((BinaryScan.clock n).monotone (Nat.le_refl _) (Nat.le_refl _) (by simp))
    (ClockCycle.value_lt n)

theorem size_bound (n B d : Nat) (hd : d ≤ n+1) :
    BinaryScan.size d ((n+2)^B) ≤ (n+2)^(B+6) := by
  have h : 4*d+2 ≤ (n+2)^4 := by
    have h1 := Nat.mul_le_mul_left (n+2) (Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 3)
    rw [← Nat.pow_succ'] at h1
    change (n+2)*8 ≤ (n+2)^4 at h1
    omega
  have hh := Nat.mul_le_mul h (plus_two n B)
  rw [← Nat.pow_add, show 4+(B+2) = B+6 by omega] at hh
  exact hh

theorem SmallNat.shift (hf : SmallNat f) (i : Nat) : SmallNat (fun x => f x / 2^i) :=
  fun x => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hf x)

theorem SmallNat.clip (hf : SmallNat f) (i : Nat) : SmallNat (fun x => f x % 2^i) :=
  fun x => Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hf x)

theorem SmallNat.sub (hf : SmallNat f) (g : State n → Nat) :
    SmallNat (fun x => f x - g x) := fun x => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hf x)

theorem Field.lt (hf : Field B f) (hg : Field C g) (e : Fin n)
    (fu : SmallNat f) (fv : SmallNat g) :
    Cheap (max B C+6) (fun x => decide (f x < g x)) := by
  have h := BinaryScan.lt e ((hf.raise (Nat.le_max_left B C)).bits n)
    ((hg.raise (Nat.le_max_right B C)).bits n) fu fv
  exact h.monotone (by omega) (size_bound _ _ _ (by omega))

theorem Field.eq (hf : Field B f) (hg : Field C g) (e : Fin n)
    (fu : SmallNat f) (fv : SmallNat g) :
    Cheap (2*(max B C+6)+1) (fun x => decide (f x = g x)) := by
  have h1 := hf.lt hg e fu fv
  have h2 := hg.lt hf e fv fu
  rw [Nat.max_comm C B] at h2
  rw [Nat.two_mul]
  refine (h1.merge h2 (fun a b => !(a || b))).congr ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem Field.add (hf : Field B f) (hg : Field C g) (e : Fin n)
    (fu : SmallNat f) (fv : SmallNat g) :
    Field (max B C+6) (fun x => f x + g x) := by
  have h := BinaryScan.add e ((hf.raise (Nat.le_max_left B C)).bits (n+1))
    ((hg.raise (Nat.le_max_right B C)).bits (n+1))
  refine of_bits (h.monotone (Nat.le_refl _) (by omega) (size_bound _ _ _ (by omega))) ?_
  intro x
  change f x + g x < 2^(n+1)
  rw [Nat.pow_succ]
  have hf' := fu x
  have hg' := fv x
  omega

theorem Field.sub (hf : Field B f) (hg : Field C g) (e : Fin n)
    (fu : SmallNat f) (fv : SmallNat g) :
    Field (max B C+6) (fun x => f x - g x) := by
  have h := BinaryScan.sub e ((hf.raise (Nat.le_max_left B C)).bits n)
    ((hg.raise (Nat.le_max_right B C)).bits n) fu fv
  exact of_bits (h.monotone (Nat.le_refl _) (by omega) (size_bound _ _ _ (by omega)))
    (fu.sub g)

#print axioms Field.lt
#print axioms Field.eq
#print axioms Field.add
#print axioms Field.sub
#print axioms Field.mux
#print axioms Field.clock
#print axioms size_bound
end ReturnFocus.ScanKit
