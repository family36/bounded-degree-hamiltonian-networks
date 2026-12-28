import D300PinCore
import D300ShearTests

namespace ReturnFocus.D300Pin
open Formula (Bits)
open D300 (Root scanWidth)
open D300Cert (LocalCover)
open D300Formula (Reads Raw)
open D300Fetch (Arg)
open D300Location (Affine)
open D300Word (L Pins assign)
open D300Part (shearGate)
open D300Digits (shear_aux shear_cell shear_index)
open ShearIndex (Sh)
open ShearScan (loN hiN auxOK bitOK firstN secondN truth)
variable {n p r t k a T : Nat} {R S : Bits n → Prop}
  {z d : Bits n → Nat}

def shearPins (hp : 20 ≤ p) (hr : r < 10*3^p) (g : Sh p) (l j : Nat) :
    Pins (ShearGate.pos (64+r) g) :=
  ⟨ShearIndex.select (assign hp hr) (ShearIndex.enough r) l g j,
   CarryLeaf.Quad.aux _ (ShearIndex.spare (ShearIndex.enough r) j),
   ShearIndex.dirty_away _ _ _ _ _⟩

theorem shear_view (hp : 20 ≤ p) (hr : r < 10*3^p) (g : Sh p) (l j : Nat) :
    view (shearPins hp hr g l j) =
      (truth (64+r) (L p) j l g.dst.val g.src.val,
       firstN (64+r) (L p) j l g.dst.val g.src.val,
       secondN (64+r) (L p) j l g.dst.val g.src.val,
       if j = 2 then 1 else 2) := by
  obtain ⟨ha,hb,hf⟩ := ShearScan.selected (assign hp hr) (fun _ => rfl)
    (ShearIndex.enough r) j l g
  dsimp only [view,shearPins]
  rw [ha,hb,hf,ShearIndex.spare]
  split <;> rfl

theorem Lines.wireLow (e : Lines p r t z) {j : Bits n → BeforeAfter.Site (L p)}
    (hj : Affine S p (fun x => (j x).val)) :
    Wire p r t S z (fun x => loN (64+r) (L p) (j x).val) :=
  fun _ he => (e.low (i:=j) hj).congr (fun x hx =>
    Fin.ext ((ShearScan.low_val _ _).trans (he x hx).symm))

theorem Lines.wireHigh (e : Lines p r t z) {j : Bits n → BeforeAfter.Site (L p)}
    (hj : Affine S p (fun x => (j x).val)) :
    Wire p r t S z (fun x => hiN (64+r) (L p) (j x).val) :=
  fun _ he => (e.high (i:=j) hj).congr (fun x hx =>
    Fin.ext ((ShearScan.high_val _ _).trans (he x hx).symm))

theorem shear_targets (e : Lines p r t z) {g : Bits n → Sh p}
    (ht : Affine R p (fun x => (g x).dst.val)) (hs : Affine R p (fun x => (g x).src.val))
    (j : Fin 4) : Arg R (9+4*t) z (fun x => ShearGate.pos (64+r) (g x) j) := by
  by_cases h₀ : j.val = 0
  · simp only [ShearGate.pos,ite_eq_left h₀]
    exact e.low (i:=fun x => (g x).dst) ht
  by_cases h₁ : j.val = 1
  · simp only [ShearGate.pos,ite_eq_right h₀,ite_eq_left h₁]
    exact e.high (i:=fun x => (g x).dst) ht
  by_cases h₂ : j.val = 2
  · simp only [ShearGate.pos,ite_eq_right h₀,ite_eq_right h₁,ite_eq_left h₂]
    exact e.low (i:=fun x => (g x).src) hs
  · simp only [ShearGate.pos,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂]
    exact e.high (i:=fun x => (g x).src) hs

theorem shearTable (hp : 20 ≤ p) (hr : r < 10*3^p) (v : Guard.Frame Carry.Four)
    (i : Nat) (g : Bits n → Sh p) (l : Bits n → Nat)
    (e : Lines p r t z) (hf : Fetch p r t k R z)
    (ht : Affine R p (fun x => (g x).dst.val)) (hs : Affine R p (fun x => (g x).src.val))
    (sub : ∀ x, S x → R x) (h : Reads (18+4*t) S) (pred : Carry.Pair → Bool)
    {A B D : Bits n → Nat}
    (ha : Wire p r t S z A) (hb : Wire p r t S z B) (hd : Wire p r t S z D)
    (he : ∀ x, S x → view (shearPins hp hr (g x) (l x) (d x)) =
      (pred,A x,B x,D x)) :
    LocalCover t k S (fun x => shearGate hp hr v i (g x) (l x) (d x) (z x)) :=
  table (u:=fun x => ShearGate.pos (64+r) (g x)) Leaf.four v i
    (fun x => shearPins hp hr (g x) (l x) (d x)) (fun _ => ShearGate.pos_inj _ _)
    hf sub h (shear_targets (g:=g) e (ht.mono sub) (hs.mono sub)) pred ha hb hd he

theorem shear (root : Root p a t T) (hp : 20 ≤ p) (hr : r < 10*3^p)
    (e : Lines p r t z) (hf : Fetch p r t k R z)
    (v : Guard.Frame Carry.Four) (i : Nat) (g : Bits n → Sh p) (l : Bits n → Nat)
    (hR : Reads (11+4*t) R) (hd : Raw d) (hb : ∀ x, R x → d x < 2^(scanWidth p-2))
    (ht : Affine R p (fun x => (g x).dst.val)) (hs : Affine R p (fun x => (g x).src.val))
    (hl : Affine R p l) :
    LocalCover t (k+4) R (fun x => shearGate hp hr v i (g x) (l x) (d x) (z x)) := by
  have ad := Affine.raw hd hb
  refine branch hR (ad.lt_const root (64+r)) (by omega) ?_ ?_
  · intro S sub hS small
    refine freeze hS ((ad.eq_const root 0).mono sub) (by omega) 1 0 ?_
    intro U su hU second hsecond
    have sub' (x) (hx : U x) := sub x (su x hx)
    refine freeze hU ((ad.eq_const root 2).mono sub') (by omega) 1 2 ?_
    intro V sv hV spare hspare
    have sub'' (x) (hx : V x) := sub' x (sv x hx)
    refine freeze hV ((shear_aux root hd hb hl ht).mono sub'') (by omega)
      (Prod.fst : Carry.Pair → Bool) (fun _ => true) ?_
    intro W sw hW pred hpred
    have su' (x) (hx : W x) := sv x (sw x hx)
    have incl (x) (hx : W x) := sub'' x (sw x hx)
    refine shearTable hp hr v i g l e hf ht hs incl (hW.raise (by omega)) pred
      (e.wire (ad.mono incl)) (e.const second) (e.const spare) ?_
    intro x hx
    have aux := small x (su x (su' x hx))
    rw [shear_view,truth,firstN,secondN,ite_eq_left aux,ite_eq_left aux,ite_eq_left aux,
      hpred x hx,hsecond x (su' x hx),hspare x (sw x hx)]
  · intro S sub hS big
    have bound (x) (hx : S x) := hb x (sub x hx)
    have hk (x) (hx : S x) := Nat.le_of_not_gt (big x hx)
    have cell := shear_cell root (64+r) (L p) hd bound (hl.mono sub)
      (ht.mono sub) (hs.mono sub) hk
    refine LocalCover.raise (k:=k+1) ?_ (by omega)
    refine branch hS cell (by omega) ?_ ?_
    · intro U su hU live
      have sub' (x) (hx : U x) := sub x (su x hx)
      obtain ⟨j,hj,eq⟩ := shear_index (64+r) (L p) hd
        (fun x hx => hb x (sub' x hx)) (fun x hx => hk x (su x hx)) live
      refine shearTable hp hr v i g l e hf ht hs sub' (hU.raise (by omega))
        Carry.nonzero (e.wireLow (j:=j) hj) (e.wireHigh (j:=j) hj) (e.const 2) ?_
      intro x hx
      have aux := big x (su x hx)
      have h2 : d x ≠ 2 := by omega
      simp only [shear_view,truth,firstN,secondN,ite_eq_right aux,ite_eq_left (live x hx),
        ite_eq_right h2,eq x hx]
    · intro U su hU off
      have sub' (x) (hx : U x) := sub x (su x hx)
      refine shearTable hp hr v i g l e hf ht hs sub' (hU.raise (by omega))
        (fun _ => true) (e.const 0) (e.const 1) (e.const 2) ?_
      intro x hx
      have aux := big x (su x hx)
      have h2 : d x ≠ 2 := by omega
      simp only [shear_view,truth,firstN,secondN,ite_eq_right aux,ite_eq_right (off x hx),
        ite_eq_right h2]

#check shear
#print axioms shear_view
#print axioms Lines.wireLow
#print axioms Lines.wireHigh
#print axioms shear_targets
#print axioms shearTable
#print axioms shear
end ReturnFocus.D300Pin
