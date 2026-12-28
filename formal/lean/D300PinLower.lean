import D300PinUnary

namespace ReturnFocus.D300Pin
open Formula (Bits)
open D300 (Root)
open D300Cert (LocalCover)
open D300Formula (Reads)
open D300Fetch (Arg)
open D300Location (Affine)
open D300Word (L C lowerPins enough startPin)
open D300Part (lowerGate notGate)
open CarryLeaf (Triple.pos)
open CarryLeaf
variable {n p r t k a T : Nat} {R S : Bits n → Prop}
  {z d : Bits n → Nat}

def window (p r : Nat) (u : Fin (C p r)) : Carry.Window (Route.n p r) :=
  SeedIndex.win (64+r) (L p) u.val u.isLt

theorem lower_view (u : Fin (C p r)) (j : Nat) :
    view (lowerPins (enough p r) (window p r u) j) =
      let b := startPin u.val
      if j < u.val then (Prod.fst,j,nextA b j,nextB b j)
      else ((fun _ => true),b,b+1,b+2) := by
  rw [lowerPins,dite_eq_left (show (window p r u).upper.val = (window p r u).t+2 from rfl)]
  dsimp only
  by_cases h : j < u.val
  · rw [dite_eq_left (show j < (window p r u).t from h),ite_eq_left h]
    rfl
  · rw [dite_eq_right (show ¬ j < (window p r u).t from h),ite_eq_right h,view_empty]
    rfl

theorem lower_targets (e : Lines p r t z) {u : Bits n → Fin (C p r)}
    (hu : Affine R p (fun x => (u x).val)) (j : Fin 3) :
    Arg R (9+4*t) z (fun x => Triple.pos (window p r (u x)) j) := by
  apply e.site
  by_cases h₀ : j.val = 0
  · simp only [Triple.pos,ite_eq_left h₀]
    exact hu
  by_cases h₁ : j.val = 1
  · simp only [Triple.pos,ite_eq_right h₀,ite_eq_left h₁]
    exact hu.add_const 1
  · simp only [Triple.pos,ite_eq_right h₀,ite_eq_right h₁]
    exact hu.add_const 2

theorem lowerTable (v : Guard.Frame Carry.Three) (i : Nat) (u : Bits n → Fin (C p r))
    (e : Lines p r t z) (hf : Fetch p r t k R z)
    (hu : Affine R p (fun x => (u x).val)) (sub : ∀ x, S x → R x)
    (hs : Reads (18+4*t) S) (pred : Carry.Pair → Bool) {A B D : Bits n → Nat}
    (ha : Wire p r t S z A) (hb : Wire p r t S z B) (hd : Wire p r t S z D)
    (he : ∀ x, S x → view (lowerPins (enough p r) (window p r (u x)) (d x)) =
      (pred,A x,B x,D x)) :
    LocalCover t k S (fun x => lowerGate p r v i (u x) (d x) (z x)) :=
  table (u:=fun x => Triple.pos (window p r (u x))) Leaf.three v i
    (fun x => lowerPins (enough p r) (window p r (u x)) (d x)) (fun _ => Triple.inj _)
    hf sub hs (lower_targets e (hu.mono sub)) pred ha hb hd he

theorem lower (root : Root p a t T) (e : Lines p r t z) (hf : Fetch p r t k R z)
    (v : Guard.Frame Carry.Three) (i : Nat) (u : Bits n → Fin (C p r))
    (hR : Reads (11+4*t) R) (hd : Affine R p d) (hu : Affine R p (fun x => (u x).val)) :
    LocalCover t (k+4) R (fun x => lowerGate p r v i (u x) (d x) (z x)) := by
  refine freeze hR (hu.lt_const root 4) (by omega) 6 0 ?_
  intro S sub hs b hb
  have base (x) (hx : S x) : startPin (u x).val = b := hb x hx
  refine branch hs ((hd.lt hu root).mono sub) (by omega) ?_ ?_
  · intro U su hU live
    refine fixes root hU (by omega) ((hd.mono sub).mono su) b ?_
    intro V sv hV y w hy hw
    have sv' (x) (hx : V x) := su x (sv x hx)
    have sub' (x) (hx : V x) := sub x (sv' x hx)
    refine lowerTable v i u e hf hu sub' (hV.raise (by omega)) Prod.fst
      (e.wire (hd.mono sub')) (e.const y) (e.const w) ?_
    intro x hx
    rw [lower_view,base x (sv' x hx)]
    dsimp only
    rw [ite_eq_left (live x (sv x hx)),hy x hx,hw x hx]
  · intro U su hU off
    have sub' (x) (hx : U x) := sub x (su x hx)
    refine LocalCover.raise (k:=k) ?_ (by omega)
    refine lowerTable v i u e hf hu sub' (hU.raise (by omega)) (fun _ => true)
      (e.const b) (e.const (b+1)) (e.const (b+2)) ?_
    intro x hx
    rw [lower_view,base x (su x hx)]
    dsimp only
    rw [ite_eq_right (off x hx)]

theorem neg (e : Lines p r t z) (hf : Fetch p r t k R z)
    (i : Nat) (hR : Reads (11+4*t) R) :
    LocalCover t k R (fun x => notGate p r i (z x)) := by
  by_cases hi : i = 0
  · let f := fun (_ : Bits n) (_ : Unit) => (0 : Fin (Route.n p r))
    have hx := hf (S:=R) (fun _ h => h) (hR.raise (by omega)) (some (.neg ())) f
      (fun _ => e.site (Affine.const 0)) (by
        intro x _ g hg
        change some (Borrow.Gate.neg 0) = some g at hg
        rw [← Option.some.inj hg]
        trivial)
    apply hx.congr
    intro x _
    rw [notGate,D300Word.localGate,ite_eq_left hi]
    rfl
  · apply LocalCover.empty
    intro x _
    rw [notGate,D300Word.localGate,ite_eq_right hi]
    rfl

#check lower
#check neg
#print axioms lower_view
#print axioms lower_targets
#print axioms lowerTable
#print axioms lower
#print axioms neg
end ReturnFocus.D300Pin
