import D300PartitionSector
import D300CertGates

/- All address classes of the concrete first word. The residual hypothesis
   concerns only fixed local table entries on moving operands. -/
namespace ReturnFocus.D300Part
open Locality (Op)
open Formula (Bits)
open D300Word
open D300Cert (LocalCover)
open D300Formula (Reads Raw)
open D300Pin (Gates)
open D300 (Root)
open ClockCycle (value)
open Hierarchy (s)
variable {p r a t T : Nat} {R : Bits (s a) → Prop}
    {c j y : Bits (s a) → Nat}

theorem jobs_cover (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t 23 (s a) root.size hr) (hR : Reads (6+4*t) R) (k : Kind)
    (hc : Raw c) (hj : Raw j) (hy : Raw y) :
    LocalCover t 51 R (fun x => command root.size hr k (depth p r) (c x) (j x) (y x)) := by
  refine pulse (K:=45) root hr hR k hc hj hy ?_
  intro b wd ws v S hS bc bj hd hs
  obtain ⟨dst,src,len⟩ := moving_affine root.size k b wd ws hc hj bc bj hd hs
  exact LocalCover.shear root hr gates hS (hy.pathOf p (depth p r)) hy v
    (fun x => moving root.size k b (c x) (j x)) (fun x => length k b p (c x)) dst src len

theorem patch_cover (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t 23 (s a) root.size hr) (hR : Reads (6+4*t) R) (hy : Raw y) :
    LocalCover t 45 R (fun x => carryAt p r (y x) (patchAt p r (depth p r))) := by
  let h := depth p r
  let J (x : Bits (s a)) := index p h (y x)
  have hj : Raw J := (hy.leaf p).tile h
  have hv := D300Digits.raw_bound hj root (c:=L p) (by have := cells p; omega)
  let S (x : Bits (s a)) := R x ∧ J x < L p
  have hS : Reads (10+4*t) S := (hR.and hv).raise (by omega)
  refine LocalCover.guard _ hv (fun x _ he => patch_none p r h (y x) he) ?_
  apply (LocalCover.patch root hr gates hS ((hy.leaf p).carryPath h) hy Carry.patchFrame
    (fun x => asFin (positive root.size) (J x))
    (patch_affine root.size hj (fun _ hx => hx.2))).congr
  intro x hx
  have hx' : J x < L p := hx.2
  rw [patch_eq p r h (y x) hx',asFin_eq _ hx']
  rfl

theorem lower_cover (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t 23 (s a) root.size hr) (hR : Reads (6+4*t) R) (hy : Raw y) :
    LocalCover t 45 R (fun x => carryAt p r (y x) (lowerAt p r (depth p r))) := by
  let h := depth p r
  let J (x : Bits (s a)) := index p h (y x)
  have hj : Raw J := (hy.leaf p).tile h
  have hv := D300Digits.raw_bound hj root (c:=C p r) (by have := C_bound root.size hr; omega)
  let S (x : Bits (s a)) := R x ∧ J x < C p r
  have hS : Reads (10+4*t) S := (hR.and hv).raise (by omega)
  refine LocalCover.guard _ hv (fun x _ he => lower_none p r h (y x) he) ?_
  apply (LocalCover.lower root hr gates hS ((hy.leaf p).carryPath h) hy Carry.carryFrame
    (fun x => reverseAt p r (J x)) (lower_affine root.size hr hj (fun _ hx => hx.2))).congr
  exact fun x hx => (lower_reverse p r h (y x) hx.2).symm

theorem not_cover (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t 23 (s a) root.size hr) (hR : Reads (6+4*t) R) (hy : Raw y) :
    LocalCover t 35 R (fun x => notAt p r (y x)) := by
  have hv := (D300Digits.not_leaf hy root).raise (root_digits root).1
  refine LocalCover.guard _ hv (fun x _ he => by rw [notAt,ite_eq_right he]) ?_
  apply (LocalCover.neg root hr gates ((hR.and hv).raise (by omega)) hy).congr
  intro x hx
  rw [notAt,ite_eq_left hx.2]; rfl

theorem partition (root : Root p a t T) (hr : r < 10*3^p)
    (gates : Gates p r t 23 (s a) root.size hr) :
    LocalCover t 54 (fun _ => True) (fun x : Bits (s a) =>
      reader root.size hr (value (s a) x)) := by
  apply sectors root hr
  intro q hq S hS y hy
  let h := depth p r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with hq|hq|hq|hq|hq|hq <;> subst q
  · exact (jobs_cover root hr gates hS .fan (Raw.constant 0) (hy.job p h) (hy.inJob p h)).congr
      (fun x _ => (fan_command root.size hr h (y x)).symm)
  · have hi := hy.inRow p h
    exact (jobs_cover root hr gates hS .cut (hy.row p h) (hi.job p h) (hi.inJob p h)).congr
      (fun x _ => (cut_command root.size hr h (y x)).symm)
  · exact (patch_cover root hr gates hS hy).raise (by decide)
  · exact (lower_cover root hr gates hS hy).raise (by decide)
  · exact (not_cover root hr gates hS hy).raise (by decide)
  · exact (jobs_cover root hr gates hS .back (Raw.constant 0) (hy.job p h) (hy.inJob p h)).congr
      (fun x _ => (back_command root.size hr h (y x)).symm)

#check jobs_cover
#check partition
#print axioms jobs_cover
#print axioms patch_cover
#print axioms lower_cover
#print axioms not_cover
#print axioms partition
end ReturnFocus.D300Part
