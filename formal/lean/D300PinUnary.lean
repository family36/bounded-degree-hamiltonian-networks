import D300PinCore

namespace ReturnFocus.D300Pin
open Formula (Bits)
open Locality (Op)
open D300 (Root)
open D300Cert (LocalCover)
open D300Formula (Reads)
open D300Location (Affine)
open D300Word (unary empty)
open CarryLeaf (Away)
variable {n p r t k a T c m h : Nat} {R : Bits n → Prop} {f : Bits n → Op}
  {d : Bits n → Nat}

def nextA (b j : Nat) := if j = b then b+1 else b
def nextB (b j : Nat) := if j ≤ b+1 ∧ b ≤ j then b+2 else b+1

theorem view_unary {u : Fin c → Fin m} (b : Nat) (fit : b+2 < m)
    (free : ∀ i : Fin m, b ≤ i.val → i.val ≤ b+2 → Away u i)
    (j : Fin m) (hj : Away u j) :
    view (unary b fit free j hj id) =
      (Prod.fst,j.val,nextA b j.val,nextB b j.val) := rfl

theorem view_empty {u : Fin c → Fin m} (b : Nat) (fit : b+2 < m)
    (free : ∀ i : Fin m, b ≤ i.val → i.val ≤ b+2 → Away u i) :
    view (empty b fit free) = (fun _ => true,b,b+1,b+2) := by
  change ((fun _ : Carry.Pair => true),b,nextA b b,nextB b b) = _
  simp [nextA,nextB]

theorem fixes (root : Root p a t T) (hs : Reads h R) (hle : 7+4*t ≤ h)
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
end ReturnFocus.D300Pin
