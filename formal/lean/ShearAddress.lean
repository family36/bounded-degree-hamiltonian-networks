import ShearIndex
import GuardScan
import Field

/-!
Unpack any physical address into five fields. The carry from each group
of low bits is accounted for by the quotient used by the next field.
An address outside the job is read as Op.nop, not reduced modulo the job.
-/
namespace ReturnFocus.ShearScan
open AlignedRoute (d lookup)
open ShearIndex (Assign job jobWidth rootWidth halfWidth gateAt within address)
open SeedLower (Job)
open PaddedLeaf (leafWidth)
open GuardScan (path)

variable {p r : Nat}

def zOf (p t : Nat) := t % 2^(d p)
def iOf (p t : Nat) := t / 2^(d p) % 2^12
def pathOf (p h t : Nat) := t / 2^(2*p+21) % 2^(2*h)
def qOf (p h t : Nat) := t / 2^(2*p+21+2*h) % 2^3
def sOf (p h t : Nat) := BinaryScan.bit t (2*p+21+2*h+3)

private theorem pair (t a b : Nat) :
    (t / a % b)*a + t%a = t % (b*a) := by
  rw [Nat.mul_comm b a,Nat.mod_mul,Nat.add_comm,Nat.mul_comm (t/a % b)]

theorem eLeaf (p : Nat) : leafWidth p = 2^(2*p+21) := by
  rw [leafWidth,d,← Nat.pow_add,show 12+(2*p+9) = 2*p+21 by omega]

theorem eRoot (p h : Nat) : rootWidth p h = 2^(2*p+21+2*h) := by
  rw [rootWidth,SeedIndex.width_two,eLeaf,← Nat.pow_add,Nat.add_comm (2*h)]

theorem eHalf (p h : Nat) : halfWidth p h = 2^(2*p+21+2*h+3) := by
  rw [halfWidth,eRoot,Nat.pow_add _ _ 3,Nat.mul_comm]

theorem withinOf (p h t : Nat) :
    within p (path h (pathOf p h t)) (iOf p t) (zOf p t) = t % rootWidth p h := by
  rw [within,GuardScan.ordinal_eq]
  have ht : pathOf p h t < 2^(2*h) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.mod_eq_of_lt ht, iOf,zOf,pair,← leafWidth]
  rw [show pathOf p h t = t / leafWidth p % 2^(2*h) by rw [eLeaf]; rfl,
    pair,rootWidth,SeedIndex.width_two]

theorem addressOf (p h t : Nat) (ht : t < jobWidth p h) :
    address p (sOf p h t) (qOf p h t) (path h (pathOf p h t))
      (iOf p t) (zOf p t) = t := by
  rw [address,GuardScan.path_length,withinOf]
  have hq : qOf p h t = t / rootWidth p h % 8 := by rw [eRoot]; rfl
  rw [hq,pair,← halfWidth,sOf,BinaryScan.bit,← eHalf]
  have hp : 0 < halfWidth p h := by rw [eHalf]; exact Nat.two_pow_pos _
  have hs : t / halfWidth p h < 2 := (Nat.div_lt_iff_lt_mul hp).mpr ht
  have he := Nat.mod_add_div t (halfWidth p h)
  rw [Nat.mod_eq_of_lt hs]
  have small (x : Nat) (hx : x < 2) : x = 0 ∨ x = 1 := by omega
  rcases small _ hs with hz|hz
  · rw [hz,Nat.mul_zero,Nat.add_zero] at he
    simp [hz,he]
  · rw [hz,Nat.mul_one] at he
    simp only [hz,beq_self_eq_true,↓reduceIte,Nat.add_comm (halfWidth p h),he]

theorem job_at (a : Assign p r) (h : Nat) (hr : r < 10*3^p) (j : Job p) (t : Nat) :
    ((job a h j)[t]?).getD .nop =
      if t < jobWidth p h then
        lookup p r (gateAt a j (sOf p h t) (qOf p h t)
          (path h (pathOf p h t)) (iOf p t)) (zOf p t)
      else .nop := by
  split
  next ht =>
    have he := ShearIndex.job_read a hr j (sOf p h t)
      (show qOf p h t < 8 from Nat.mod_lt _ (by decide)) (path h (pathOf p h t))
      (show iOf p t < 2^12 from Nat.mod_lt _ (Nat.two_pow_pos _))
      (show zOf p t < 2^(d p) from Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [GuardScan.path_length,addressOf p h t ht] at he
    rw [he]
    rfl
  next ht =>
    have hl : (job a h j).length ≤ t := by rw [ShearIndex.job_length a h hr j]; omega
    rw [List.getElem?_eq_none hl]
    rfl

#print axioms eLeaf
#print axioms eRoot
#print axioms eHalf
#print axioms withinOf
#print axioms addressOf
#print axioms job_at

end ReturnFocus.ShearScan
