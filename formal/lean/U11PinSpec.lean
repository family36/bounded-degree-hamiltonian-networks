import U11PinFetch
import U11PartitionShape
import U11LocationAffine

namespace ReturnFocus.U11Pin
open Formula (Bits)
open U11Formula (Raw Reads)
open U11Cert (LocalCover)
open U11Location (Affine)
open U11Part (shearGate patchGate lowerGate notGate)
open D300Word (L C)

/-- After fixing the frame and table index, the moving addresses
    have two raw streams per coordinate on the current domain. -/
structure Gates (p r t k n : Nat) (hp : 20 ≤ p) (hr : r < 10*3^p) : Prop where
  shear : ∀ {R : Bits n → Prop} {z d : Bits n → Nat}
    (v : Guard.Frame Carry.Four) (i : Nat) (g : Bits n → ShearIndex.Sh p) (l : Bits n → Nat),
    Reads (11+U11Formula.g t) R → Raw z → Raw d → (∀ x, R x → d x < 26*3^p) →
    Affine R p (fun x => (g x).dst.val) → Affine R p (fun x => (g x).src.val) →
    Affine R p l →
    LocalCover t k R (fun x => shearGate hp hr v i (g x) (l x) (d x) (z x))
  patch : ∀ {R : Bits n → Prop} {z d : Bits n → Nat}
    (v : Guard.Frame Carry.Four) (i : Nat) (u : Bits n → Fin (L p)),
    Reads (11+U11Formula.g t) R → Raw z → Raw d → (∀ x, R x → d x < 26*3^p) →
    Affine R p (fun x => (u x).val) →
    LocalCover t k R (fun x => patchGate p r v i (u x) (d x) (z x))
  lower : ∀ {R : Bits n → Prop} {z d : Bits n → Nat}
    (v : Guard.Frame Carry.Three) (i : Nat) (u : Bits n → Fin (C p r)),
    Reads (11+U11Formula.g t) R → Raw z → Raw d → (∀ x, R x → d x < 26*3^p) →
    Affine R p (fun x => (u x).val) →
    LocalCover t k R (fun x => lowerGate p r v i (u x) (d x) (z x))
  neg : ∀ {R : Bits n → Prop} {z : Bits n → Nat} (i : Nat),
    Reads (11+U11Formula.g t) R → Raw z →
    LocalCover t k R (fun x => notGate p r i (z x))

theorem Gates.raise {p r t k k' n : Nat} {hp : 20 ≤ p} {hr : r < 10*3^p}
    (g : Gates p r t k n hp hr) (hk : k ≤ k') : Gates p r t k' n hp hr :=
  ⟨fun v i f l h hz hd hb ht hs hl => (g.shear v i f l h hz hd hb ht hs hl).raise hk,
   fun v i u h hz hd hb hu => (g.patch v i u h hz hd hb hu).raise hk,
   fun v i u h hz hd hb hu => (g.lower v i u h hz hd hb hu).raise hk,
   fun i h hz => (g.neg i h hz).raise hk⟩

#check Gates.mk
#print axioms Gates.raise
end ReturnFocus.U11Pin
