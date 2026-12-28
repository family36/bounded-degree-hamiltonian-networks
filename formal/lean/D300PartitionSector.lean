import D300PartitionPositions

/- The full quotient by 2^(12*p) is retained. The finite list enumerates
   all possibly ordinary regions, so high unused digits never alias. -/
namespace ReturnFocus.D300Part
open Locality (Op)
open Formula (Bits)
open D300Word
open D300Cert (LocalCover)
open D300Formula (Reads Raw)
open D300 (Root)
open ClockCycle (value)
open Hierarchy (s)
variable {p r a t T : Nat}

theorem ordinary_region (hp : 20 ≤ p) (hr : r < 10*3^p) (h y q : Nat)
    (hn : sectionAt hp hr h y q ≠ .nop) (he : sectionAt hp hr h y q ≠ .ring) :
    q ∈ [1,2,3,4,5,6] := by
  match q with
  | 0 =>
    rw [sectionAt] at hn he
    split at hn
    next h => exact False.elim (he (ite_eq_left h))
    next _ => contradiction
  | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | _+7 => exact False.elim (hn rfl)

theorem sectors (root : Root p a t T) (hr : r < 10*3^p)
    (sub : ∀ q ∈ [1,2,3,4,5,6], ∀ R : Bits (s a) → Prop, Reads (6+4*t) R →
      ∀ y : Bits (s a) → Nat, Raw y →
        LocalCover t 51 R (fun x => sectionAt root.size hr (depth p r) (y x) q)) :
    LocalCover t 54 (fun _ => True) (fun x : Bits (s a) =>
      reader root.size hr (value (s a) x)) := by
  let sec (x : Bits (s a)) := value (s a) x / blockSize p
  let loc (x : Bits (s a)) := value (s a) x % blockSize p
  refine LocalCover.split (d:=3) (k:=51) [1,2,3,4,5,6] sec (by decide) (by decide)
    (fun x _ hn he => ordinary_region root.size hr (depth p r) (loc x) (sec x) hn he) ?_
  intro q hq
  have hR : Reads (6+4*t) (fun x => True ∧ sec x = q) :=
    (D300Digits.raw_eq ((Raw.clock (s a)).section p) root q).congr
      (fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩)
  apply (sub q hq _ hR loc ((Raw.clock _).block p)).congr
  intro x hx
  rw [← hx.2]; rfl

theorem patch_none (p r h y : Nat) (hj : ¬ index p h y < L p) :
    carryAt p r y (patchAt p r h) = .nop := by
  unfold index at hj
  rw [carryAt,patchAt,dite_eq_right hj]; rfl

theorem lower_none (p r h y : Nat) (hj : ¬ index p h y < C p r) :
    carryAt p r y (lowerAt p r h) = .nop := by
  unfold index at hj
  rw [carryAt,lowerAt,dite_eq_right hj]; rfl

theorem lower_reverse (p r h y : Nat) (hi : index p h y < C p r) :
    carryAt p r y (lowerAt p r h) =
      lowerGate p r (GuardScan.applyPerm Carry.carryFrame (perm h (route p h y)))
        (ShearScan.iOf p y) (reverseAt p r (index p h y))
        (pred h (route p h y)) (ShearScan.zOf p y) := by
  rw [lower_eq p r h y hi,reverseAt,asFin_eq _ (show C p r-1-index p h y < C p r from
    (desc hi).1)]

#check sectors
#print axioms ordinary_region
#print axioms sectors
#print axioms patch_none
#print axioms lower_none
#print axioms lower_reverse
end ReturnFocus.D300Part
