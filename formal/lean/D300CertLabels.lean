import D300CertRoute
import D300Digits

namespace ReturnFocus.D300Cert
open Formula (Bits)
open D300Formula (Reads Raw)
open D300Digits (Short route_width)
open D300 (Root)
open D300Word (depth)
open Hierarchy (s)
open Locality (Op)
open ShearScan (iOf zOf)
open D300Part (perm pred)
open GuardScan (applyPerm)

variable {p r a t T k : Nat} {R : Bits (s a) → Prop}
  {u y : Bits (s a) → Nat} {α : Type}

theorem pred_bound (hp : 20 ≤ p) (hr : r < 10*3^p) (x : Nat) :
    pred (depth p r) x < 26*3^p :=
  Nat.lt_trans (GuardScan.pred_lt _ _ _) (route_width hp hr).2.1

/-- The route resolves the symbolic frame and the gate number. Its
    predicate is a raw address of magnitude strictly below 26·3^p.
    The gate solver may still use all of the original input x. -/
theorem LocalCover.labeled (root : Root p a t T) (hr : r < 10*3^p)
    (hR : Reads (10+4*t) R) (hu : Raw u) (hy : Raw y)
    (v : Guard.Frame α) (G : Guard.Frame α → Nat → Bits (s a) → Nat → Nat → Op)
    (sub : ∀ (S : Bits (s a) → Prop), Reads (11+4*t) S → (∀ x, S x → R x) →
      ∀ (w : Guard.Frame α) (j : Nat) (d z : Bits (s a) → Nat),
        Short S p d → (∀ x, d x < 26*3^p) → Raw z → (∀ x, z x / AlignedRoute.stride p < 8) →
          LocalCover t k S (fun x => G w j x (d x) (z x))) :
    LocalCover t (22+k) R (fun x =>
      G (applyPerm v (perm (depth p r) (u x))) (iOf p (y x)) x
        (pred (depth p r) (u x)) (zOf p (y x))) := by
  refine LocalCover.route root hR hu (route_width root.size hr).2.2 (hy.iOf p)
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) ?_
  intro q j S hS hs hq hj hd
  apply (sub S hS hs (applyPerm v q) j.val _ _ hd
    (fun x => pred_bound root.size hr (u x)) (hy.zOf p)
    (fun x => D300Digits.part_range p (y x))).congr
  intro x hx
  rw [hq x hx,hj x hx]

/-- No frame and no predicate are needed for the lone low NOT. -/
theorem LocalCover.single (root : Root p a t T) (hR : Reads (10+4*t) R)
    (hy : Raw y) (G : Nat → Nat → Op)
    (sub : ∀ (S : Bits (s a) → Prop), Reads (11+4*t) S → (∀ x, S x → R x) →
      ∀ (j : Nat) (z : Bits (s a) → Nat), Raw z → (∀ x, z x / AlignedRoute.stride p < 8) →
        LocalCover t k S (fun x => G j (z x))) :
    LocalCover t (12+k) R (fun x => G (iOf p (y x)) (zOf p (y x))) := by
  refine LocalCover.instruction root hR (hy.iOf p)
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) ?_
  intro j S hS hs hj
  apply (sub S hS hs j.val _ (hy.zOf p) (fun x => D300Digits.part_range p (y x))).congr
  intro x hx
  rw [hj x hx]

#check pred_bound
#check LocalCover.labeled
#check LocalCover.single
#print axioms pred_bound
#print axioms LocalCover.labeled
#print axioms LocalCover.single
end ReturnFocus.D300Cert

