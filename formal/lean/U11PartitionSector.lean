import U11PartitionPositions
import D300PartitionSector

/- The full quotient by 2^(12*p) is retained. The finite list enumerates
   all possibly ordinary regions, so high unused digits never alias. -/
namespace ReturnFocus.U11Part
open Locality (Op)
open Formula (Bits)
open D300Word
open U11Cert (LocalCover)
open U11Formula (Reads Raw)
open D300 (Root)
open ClockCycle (value)
open Hierarchy (s)
variable {p r a t T : Nat}

export D300Part (ordinary_region)

theorem sectors (root : Root p a t T) (hr : r < 10*3^p)
    (sub : ∀ q ∈ [1,2,3,4,5,6], ∀ R : Bits (s a) → Prop, Reads (6+U11Formula.g t) R →
      ∀ y : Bits (s a) → Nat, Raw y →
        LocalCover t 51 R (fun x => sectionAt root.size hr (depth p r) (y x) q)) :
    LocalCover t 54 (fun _ => True) (fun x : Bits (s a) =>
      reader root.size hr (value (s a) x)) := by
  let sec (x : Bits (s a)) := value (s a) x / blockSize p
  let loc (x : Bits (s a)) := value (s a) x % blockSize p
  refine LocalCover.split (d:=3) (k:=51) [1,2,3,4,5,6] sec (by decide) (by decide)
    (fun x _ hn he => ordinary_region root.size hr (depth p r) (loc x) (sec x) hn he) ?_
  intro q hq
  have hR : Reads (6+U11Formula.g t) (fun x => True ∧ sec x = q) :=
    (U11Digits.raw_eq ((Raw.clock (s a)).section p) root q).congr
      (fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩)
  apply (sub q hq _ hR loc ((Raw.clock _).block p)).congr
  intro x hx
  rw [← hx.2]; rfl

export D300Part (patch_none lower_none lower_reverse)

#check sectors
#print axioms ordinary_region
#print axioms sectors
#print axioms patch_none
#print axioms lower_none
#print axioms lower_reverse
end ReturnFocus.U11Part
