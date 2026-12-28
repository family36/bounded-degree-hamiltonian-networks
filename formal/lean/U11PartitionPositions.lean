import U11PartitionPulse
import U11Digits
import U11LocationAffine
import D300PartitionPositions

/- The wrap bits make the positions affine on each group, including
   the descending jobs and the final cell of the circular array. -/
namespace ReturnFocus.U11Part
open Formula (Bits)
open D300Word
open U11Location (Affine)
open U11Formula (Raw signed)
open U11Digits (route_width)
variable {p r n : Nat} {R : Bits n → Prop} {c j : Bits n → Nat}

theorem moving_affine (hp : 20 ≤ p) (k : Kind) (b wd ws : Bool)
    (hc : Raw c) (hj : Raw j)
    (bc : ∀ x, R x → c x < L p+1) (bj : ∀ x, R x → j x < L p)
    (hd : ∀ x, R x → destWrap (c x) (j x) = wd)
    (hs : ∀ x, R x → srcWrap (c x) (j x) = ws) :
    Affine R p (fun x => (moving hp k b (c x) (j x)).dst.val) ∧
    Affine R p (fun x => (moving hp k b (c x) (j x)).src.val) ∧
    Affine R p (fun x => length k b p (c x)) := by
  have eb (x) (hx : R x) : c x ≤ 128*3^p ∧ j x ≤ 128*3^p := by
    have := bc x hx
    have := bj x hx
    have := cells p
    omega
  have ej := Affine.ofSmall hj (fun x hx => (eb x hx).2)
  cases k with
  | fan =>
    refine ⟨Affine.const (L p),ej.congr ?_,Affine.const (L p+1)⟩
    intro x hx
    rw [moving,asFin_eq _ (bj x hx)]
    rfl
  | back =>
    have src := ej.const_sub (L p) (fun x hx => Nat.le_of_lt (bj x hx))
    have dst := src.sub_const 1 (fun x hx => by have := bj x hx; omega)
    refine ⟨dst.congr ?_,src.congr ?_,Affine.const (L p+1)⟩
    · intro x hx; rw [moving,asFin_eq _ (bj x hx)]; rfl
    · intro x hx; rw [moving,asFin_eq _ (bj x hx)]; rfl
  | cut =>
    refine ⟨Affine.pair hc hj eb false true (shiftBy p wd - 1) ?_,
      Affine.pair hc hj eb false true (shiftBy p ws) ?_,
      (Affine.ofSmall hc (fun x hx => (eb x hx).1)).add_const b.toNat⟩
    · intro x hx
      rw [moving,asFin_eq _ (bc x hx),asFin_eq _ (bj x hx)]
      have e := (cut_values b (p:=p) ⟨c x,bc x hx⟩ ⟨j x,bj x hx⟩).1
      dsimp only at e
      rw [hd x hx] at e
      simp only [signed,ite_true,Bool.false_eq_true,ite_false]
      omega
    · intro x hx
      rw [moving,asFin_eq _ (bc x hx),asFin_eq _ (bj x hx)]
      have e := (cut_values b (p:=p) ⟨c x,bc x hx⟩ ⟨j x,bj x hx⟩).2
      dsimp only at e
      rw [hs x hx] at e
      simp only [signed,ite_true,Bool.false_eq_true,ite_false]
      omega

export D300Part (C_pos reverseAt)

theorem patch_affine (hp : 20 ≤ p) (hj : Raw j) (bj : ∀ x, R x → j x < L p) :
    Affine R p (fun x => (asFin (positive hp) (j x)).val) := by
  have ej : Affine R p j := Affine.ofSmall hj (fun x hx => by
    have := bj x hx; have := cells p; omega)
  exact ej.congr (fun x hx => by rw [asFin_eq _ (bj x hx)])

export D300Part (C_bound)

theorem lower_affine (hp : 20 ≤ p) (hr : r < 10*3^p)
    (hj : Raw j) (bj : ∀ x, R x → j x < C p r) :
    Affine R p (fun x => (reverseAt p r (j x)).val) := by
  have ej : Affine R p j := Affine.ofSmall hj (fun x hx => by
    have := bj x hx; have := C_bound hp hr; omega)
  apply (ej.const_sub (C p r - 1) (fun x hx => by have := bj x hx; omega)).congr
  intro x hx
  rw [reverseAt,asFin_eq _ (show C p r-1-j x < C p r from (desc (bj x hx)).1)]

#check moving_affine
#check patch_affine
#check lower_affine
#print axioms moving_affine
#print axioms C_pos
#print axioms patch_affine
#print axioms C_bound
#print axioms lower_affine
end ReturnFocus.U11Part
