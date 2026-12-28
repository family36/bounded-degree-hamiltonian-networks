import U11CertLabels
import U11PinSpec

/-! Instantiate the label split for the four forms of physical gate. -/
namespace ReturnFocus.U11Cert
open Formula (Bits)
open U11Formula (Reads Raw)
open D300 (Root)
open D300Word (L C depth)
open U11Location (Affine)
open U11Part (perm pred shearGate patchGate lowerGate notGate)
open U11Pin (Gates)
open GuardScan (applyPerm)
open ShearScan (iOf zOf)
open Hierarchy (s)

variable {p r a t T k : Nat} {R : Bits (s a) → Prop} {u y : Bits (s a) → Nat}

theorem LocalCover.shear (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t k (s a) root.size hr) (hR : Reads (10+U11Formula.g t) R)
    (hu : Raw u) (hy : Raw y) (v : Guard.Frame Carry.Four)
    (g : Bits (s a) → ShearIndex.Sh p) (l : Bits (s a) → Nat)
    (hd : Affine R p (fun x => (g x).dst.val))
    (hs : Affine R p (fun x => (g x).src.val)) (hl : Affine R p l) :
    LocalCover t (22+k) R (fun x =>
      shearGate root.size hr (applyPerm v (perm (depth p r) (u x))) (iOf p (y x))
        (g x) (l x) (pred (depth p r) (u x)) (zOf p (y x))) := by
  refine LocalCover.labeled root hr hR hu hy v
    (fun w i x => shearGate root.size hr w i (g x) (l x)) ?_
  intro S hS e w i d z hsh hb hz _
  exact gates.shear w i g l hS hz hsh.1 (fun x _ => hb x)
    (hd.mono e) (hs.mono e) (hl.mono e)

theorem LocalCover.patch (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t k (s a) root.size hr) (hR : Reads (10+U11Formula.g t) R)
    (hu : Raw u) (hy : Raw y) (v : Guard.Frame Carry.Four)
    (j : Bits (s a) → Fin (L p)) (hj : Affine R p (fun x => (j x).val)) :
    LocalCover t (22+k) R (fun x =>
      patchGate p r (applyPerm v (perm (depth p r) (u x))) (iOf p (y x))
        (j x) (pred (depth p r) (u x)) (zOf p (y x))) := by
  refine LocalCover.labeled root hr hR hu hy v
    (fun w i x => patchGate p r w i (j x)) ?_
  intro S hS e w i d z hsh hb hz _
  exact gates.patch w i j hS hz hsh.1 (fun x _ => hb x) (hj.mono e)

theorem LocalCover.lower (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t k (s a) root.size hr) (hR : Reads (10+U11Formula.g t) R)
    (hu : Raw u) (hy : Raw y) (v : Guard.Frame Carry.Three)
    (j : Bits (s a) → Fin (C p r)) (hj : Affine R p (fun x => (j x).val)) :
    LocalCover t (22+k) R (fun x =>
      lowerGate p r (applyPerm v (perm (depth p r) (u x))) (iOf p (y x))
        (j x) (pred (depth p r) (u x)) (zOf p (y x))) := by
  refine LocalCover.labeled root hr hR hu hy v
    (fun w i x => lowerGate p r w i (j x)) ?_
  intro S hS e w i d z hsh hb hz _
  exact gates.lower w i j hS hz hsh.1 (fun x _ => hb x) (hj.mono e)

theorem LocalCover.neg (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t k (s a) root.size hr) (hR : Reads (10+U11Formula.g t) R)
    (hy : Raw y) :
    LocalCover t (12+k) R (fun x => notGate p r (iOf p (y x)) (zOf p (y x))) :=
  LocalCover.single root hR hy (notGate p r) (fun _ hS _ j _ hz _ => gates.neg j hS hz)

#check LocalCover.shear
#check LocalCover.patch
#check LocalCover.lower
#check LocalCover.neg
#print axioms LocalCover.shear
#print axioms LocalCover.patch
#print axioms LocalCover.lower
#print axioms LocalCover.neg
end ReturnFocus.U11Cert
