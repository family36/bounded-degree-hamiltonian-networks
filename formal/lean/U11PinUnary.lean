import U11PinCore
import D300PinUnary

namespace ReturnFocus.U11Pin
open Formula (Bits)
open Locality (Op)
open D300 (Root)
open U11Cert (LocalCover)
open U11Formula (Reads)
open U11Location (Affine)
open D300Word (unary empty)
open CarryLeaf (Away)
variable {n p r t k a T c m h : Nat} {R : Bits n → Prop} {f : Bits n → Op}
  {d : Bits n → Nat}

export D300Pin (nextA nextB view_unary view_empty)

theorem fixes (root : Root p a t T) (hs : Reads h R) (hle : 7+U11Formula.g t ≤ h)
    (hd : Affine R p d) (b : Nat)
    (go : ∀ {S : Bits n → Prop}, (∀ x, S x → R x) → Reads (h+2) S →
      ∀ y z : Nat, (∀ x, S x → nextA b (d x) = y) →
      (∀ x, S x → nextB b (d x) = z) → LocalCover t k S f) :
    LocalCover t (k+2) R f := by
  refine freeze hs (hd.eq_const root b) hle (b+1) b ?_
  intro S sub read y hy
  have e := hd.mono sub
  refine freeze read ((e.le_const root (b+1)).and ((Affine.const b).le e root))
    (by omega) (b+2) (b+1) ?_
  intro U sub' read' z hz
  exact go (fun x hx => sub x (sub' x hx)) read' y z (fun x hx => hy x (sub' x hx)) hz

#check fixes
#print axioms view_unary
#print axioms view_empty
#print axioms fixes
end ReturnFocus.U11Pin
