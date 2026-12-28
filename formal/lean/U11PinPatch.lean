import U11PinUnary
import D300PinPatch

namespace ReturnFocus.U11Pin
open Formula (Bits)
open D300 (Root)
open U11Cert (LocalCover)
open U11Formula (Reads)
open U11Fetch (Arg)
open U11Location (Affine)
open D300Word (L patchPins)
open U11Part (patchGate)
open CarryLeaf (Quad.pos)
open CarryLeaf
variable {n p r t k a T m : Nat} {R S : Bits n → Prop}
  {z d : Bits n → Nat}

export D300Pin (patch_view)

theorem patch_targets (e : Lines p r t z) {u : Bits n → Fin (L p)}
    (hu : Affine R p (fun x => (u x).val)) (j : Fin 4) :
    Arg R (9+U11Formula.g t) z (fun x => Quad.pos (64+r) (u x) j) := by
  apply e.site
  by_cases h₀ : j.val = 0
  · simp only [Quad.pos,h₀,ite_true]
    exact (hu.add_const (64+r)).congr (fun x _ => Nat.add_comm _ _)
  by_cases h₁ : j.val = 1
  · simp only [Quad.pos,ite_eq_right h₀,ite_eq_left h₁]
    apply (hu.add_const (64+r+L p)).congr
    intro x _
    change (u x).val + (64+r+L p) = 64+r+(L p+(u x).val)
    omega
  by_cases h₂ : j.val = 2
  · simp only [Quad.pos,ite_eq_right h₀,ite_eq_right h₁,ite_eq_left h₂]
    exact Affine.const _
  · simp only [Quad.pos,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂]
    exact Affine.const _

theorem patchTable (v : Guard.Frame Carry.Four) (i : Nat) (u : Bits n → Fin (L p))
    (e : Lines p r t z) (hf : Fetch p r t k R z)
    (hu : Affine R p (fun x => (u x).val)) (sub : ∀ x, S x → R x)
    (hs : Reads (18+U11Formula.g t) S) (pred : Carry.Pair → Bool) {A B D : Bits n → Nat}
    (ha : Wire p r t S z A) (hb : Wire p r t S z B) (hd : Wire p r t S z D)
    (he : ∀ x, S x → view (patchPins (ShearIndex.enough r) (u x) (d x)) =
      (pred,A x,B x,D x)) :
    LocalCover t k S (fun x => patchGate p r v i (u x) (d x) (z x)) :=
  table (u:=fun x => Quad.pos (64+r) (u x)) Leaf.four v i
    (fun x => patchPins (ShearIndex.enough r) (u x) (d x)) (fun _ => Quad.inj _ _)
    hf sub hs (patch_targets e (hu.mono sub)) pred ha hb hd he

theorem patch (root : Root p a t T) (e : Lines p r t z) (hf : Fetch p r t k R z)
    (v : Guard.Frame Carry.Four) (i : Nat) (u : Bits n → Fin (L p))
    (hR : Reads (11+U11Formula.g t) R) (hd : Affine R p d) (hu : Affine R p (fun x => (u x).val)) :
    LocalCover t (k+3) R (fun x => patchGate p r v i (u x) (d x) (z x)) := by
  refine branch hR (hd.lt_const root (64+r)) (by omega) ?_ ?_
  · intro S sub hs aux
    refine fixes root hs (by omega) (hd.mono sub) 0 ?_
    intro U su hu' y w hy hw
    have sub' (x) (hx : U x) := sub x (su x hx)
    refine patchTable v i u e hf hu sub' (hu'.raise (by omega)) Prod.fst
      (e.wire (hd.mono sub')) (e.const y) (e.const w) ?_
    intro x hx
    rw [patch_view,ite_eq_left (aux x (su x hx)),hy x hx,hw x hx]
  · intro S sub hs big
    let b := 64+r
    have hd' := hd.mono sub
    have hidx := hd'.sub_const b (fun x hx => Nat.le_of_not_gt (big x hx))
    have live := ((hd'.lt_const root (b+L p)).raise
      (show 6+U11Formula.g t ≤ 7+U11Formula.g t by omega)).and (hidx.eq (hu.mono sub) root).neg
    refine branch hs live (by omega) ?_ ?_
    · intro U su hU ok
      refine freeze hU ((hidx.lt (hu.mono sub) root).mono su) (by omega)
        Carry.three Carry.nonzero ?_
      intro V sv hV pred hpred
      have sv' (x) (hx : V x) := su x (sv x hx)
      have sub' (x) (hx : V x) := sub x (sv' x hx)
      have a : Affine V p (fun x => b+(d x-b)) :=
        (hd.mono sub').congr (fun x hx => (Nat.add_sub_of_le
          (Nat.le_of_not_gt (big x (sv' x hx)))).symm)
      have a' : Affine V p (fun x => b+(L p+(d x-b))) := by
        apply (a.add_const (L p)).congr
        intro x _
        omega
      refine patchTable v i u e hf hu sub' (hV.raise (by omega)) pred
        (e.wire a) (e.wire a') (e.const 0) ?_
      intro x hx
      rw [patch_view,ite_eq_right (big x (sv' x hx)),ite_eq_left (ok x (sv x hx)),hpred x hx]
    · intro U su hU bad
      have sub' (x) (hx : U x) := sub x (su x hx)
      refine LocalCover.raise (k:=k) ?_ (by omega)
      refine patchTable v i u e hf hu sub' (hU.raise (by omega)) (fun _ => true)
        (e.const 0) (e.const 1) (e.const 2) ?_
      intro x hx
      rw [patch_view,ite_eq_right (big x (su x hx)),ite_eq_right (bad x hx)]

#check patch
#print axioms patch_view
#print axioms patch_targets
#print axioms patchTable
#print axioms patch
end ReturnFocus.U11Pin
