import U11PartitionSector
import U11CertGates
import U11Pin

/- Cost and output for each of the six regions of the same concrete reader.
   The gate certificates use 12 bits throughout. Only the shear jobs split
   further into a bit, a frame number, and two wrap flags. -/
namespace ReturnFocus.U11Sector
open Formula (Bits)
open D300Word
open U11Part
open U11Cert (LocalCover)
open U11Formula (Reads Raw)
open D300 (Root)
open ClockCycle (value)
open Hierarchy (s)

variable {p r a t T : Nat} {R : Bits (s a) → Prop} {c j y : Bits (s a) → Nat}

theorem jobsLocal (root : Root p a t T) (hr : r < 10*3^p)
    (hR : Reads (6+U11Formula.g t) R) (k : Kind) (hc : Raw c) (hj : Raw j) (hy : Raw y) :
    LocalCover t (6+22+12) R (fun x =>
      command root.size hr k (depth p r) (c x) (j x) (y x)) := by
  refine pulse (K := 22+12) root hr hR k hc hj hy ?_
  intro b wd ws v S hS bc bj hd hs
  obtain ⟨dst,src,len⟩ := moving_affine root.size k b wd ws hc hj bc bj hd hs
  exact LocalCover.shear root hr (U11Pin.of_root root hr) hS (hy.pathOf p (depth p r)) hy v
    (fun x => moving root.size k b (c x) (j x)) (fun x => length k b p (c x)) dst src len

theorem patchLocal (root : Root p a t T) (hr : r < 10*3^p)
    (hR : Reads (6+U11Formula.g t) R) (hy : Raw y) :
    LocalCover t (22+12) R (fun x => carryAt p r (y x) (patchAt p r (depth p r))) := by
  let h := depth p r
  let ix (x : Bits (s a)) := index p h (y x)
  have hj : Raw ix := (hy.leaf p).tile h
  have hv := U11Digits.raw_bound hj root (c := L p) (by have := cells p; omega)
  have hS : Reads (10+U11Formula.g t) (fun x => R x ∧ ix x < L p) := (hR.and hv).raise (by omega)
  refine LocalCover.guard _ hv (fun x _ he => patch_none p r h (y x) he) ?_
  apply (LocalCover.patch root hr (U11Pin.of_root root hr) hS
    ((hy.leaf p).carryPath h) hy Carry.patchFrame (fun x => asFin (positive root.size) (ix x))
    (patch_affine root.size hj (fun _ hx => hx.2))).congr
  intro x hx
  have bound : ix x < L p := hx.2
  rw [patch_eq p r h (y x) bound,asFin_eq _ bound]
  rfl

theorem lowerLocal (root : Root p a t T) (hr : r < 10*3^p)
    (hR : Reads (6+U11Formula.g t) R) (hy : Raw y) :
    LocalCover t (22+12) R (fun x => carryAt p r (y x) (lowerAt p r (depth p r))) := by
  let h := depth p r
  let ix (x : Bits (s a)) := index p h (y x)
  have hj : Raw ix := (hy.leaf p).tile h
  have hv := U11Digits.raw_bound hj root (c := C p r) (by have := C_bound root.size hr; omega)
  have hS : Reads (10+U11Formula.g t) (fun x => R x ∧ ix x < C p r) := (hR.and hv).raise (by omega)
  refine LocalCover.guard _ hv (fun x _ he => lower_none p r h (y x) he) ?_
  exact (LocalCover.lower root hr (U11Pin.of_root root hr) hS ((hy.leaf p).carryPath h)
    hy Carry.carryFrame (fun x => reverseAt p r (ix x))
    (lower_affine root.size hr hj (fun _ hx => hx.2))).congr
      (fun x hx => (lower_reverse p r h (y x) hx.2).symm)

theorem negLocal (root : Root p a t T) (hr : r < 10*3^p)
    (hR : Reads (6+U11Formula.g t) R) (hy : Raw y) :
    LocalCover t (12+12) R (fun x => notAt p r (y x)) := by
  have hv := (U11Digits.not_leaf hy root).raise (root_digits root).1
  refine LocalCover.guard _ hv (fun x _ he => by rw [notAt,ite_eq_right he]) ?_
  apply (LocalCover.neg root hr (U11Pin.of_root root hr) ((hR.and hv).raise (by omega)) hy).congr
  intro x hx
  rw [notAt,ite_eq_left hx.2]
  rfl

/-- Keep the entire quotient, even at padded addresses. Specializing the
    local input to the remainder of the same address preserves the bound. -/
theorem atQuotient (root : Root p a t T) (hr : r < 10*3^p) (q k : Nat)
    (sub : ∀ S : Bits (s a) → Prop, Reads (6+U11Formula.g t) S → ∀ z : Bits (s a) → Nat, Raw z →
      LocalCover t k S (fun x => sectionAt root.size hr (depth p r) (z x) q)) :
    LocalCover t k (fun x : Bits (s a) => value (s a) x / blockSize p = q)
      (fun x => reader root.size hr (value (s a) x)) := by
  have hR := U11Digits.raw_eq ((Raw.clock (s a)).section p) root q
  apply (sub _ hR _ ((Raw.clock (s a)).block p)).congr
  intro x hx
  rw [reader,hx]

theorem fan (root : Root p a t T) (hr : r < 10*3^p) :
    LocalCover t 40 (fun x : Bits (s a) => value (s a) x / blockSize p = 1)
      (fun x => reader root.size hr (value (s a) x)) := by
  apply atQuotient root hr 1 40
  intro S hS z hz
  let h := depth p r
  exact (jobsLocal root hr hS .fan (Raw.constant 0) (hz.job p h) (hz.inJob p h)).congr
    (fun x _ => (fan_command root.size hr h (z x)).symm)

theorem cut (root : Root p a t T) (hr : r < 10*3^p) :
    LocalCover t 40 (fun x : Bits (s a) => value (s a) x / blockSize p = 2)
      (fun x => reader root.size hr (value (s a) x)) := by
  apply atQuotient root hr 2 40
  intro S hS z hz
  let h := depth p r
  have hi := hz.inRow p h
  exact (jobsLocal root hr hS .cut (hz.row p h) (hi.job p h) (hi.inJob p h)).congr
    (fun x _ => (cut_command root.size hr h (z x)).symm)

theorem patch (root : Root p a t T) (hr : r < 10*3^p) :
    LocalCover t 34 (fun x : Bits (s a) => value (s a) x / blockSize p = 3)
      (fun x => reader root.size hr (value (s a) x)) :=
  atQuotient root hr 3 34 (fun _ hS _ hz => patchLocal root hr hS hz)

theorem lower (root : Root p a t T) (hr : r < 10*3^p) :
    LocalCover t 34 (fun x : Bits (s a) => value (s a) x / blockSize p = 4)
      (fun x => reader root.size hr (value (s a) x)) :=
  atQuotient root hr 4 34 (fun _ hS _ hz => lowerLocal root hr hS hz)

theorem neg (root : Root p a t T) (hr : r < 10*3^p) :
    LocalCover t 24 (fun x : Bits (s a) => value (s a) x / blockSize p = 5)
      (fun x => reader root.size hr (value (s a) x)) :=
  atQuotient root hr 5 24 (fun _ hS _ hz => negLocal root hr hS hz)

theorem back (root : Root p a t T) (hr : r < 10*3^p) :
    LocalCover t 40 (fun x : Bits (s a) => value (s a) x / blockSize p = 6)
      (fun x => reader root.size hr (value (s a) x)) := by
  apply atQuotient root hr 6 40
  intro S hS z hz
  let h := depth p r
  exact (jobsLocal root hr hS .back (Raw.constant 0) (hz.job p h) (hz.inJob p h)).congr
    (fun x _ => (back_command root.size hr h (z x)).symm)

#check U11Digits.raw_bound
#print axioms U11Digits.raw_bound
#check U11Digits.raw_eq
#print axioms U11Digits.raw_eq
#check U11Digits.not_leaf
#print axioms U11Digits.not_leaf
#check U11Formula.g
#print axioms U11Formula.g
#check U11Pin.of_root
#print axioms U11Pin.of_root
#check U11Part.pulse
#print axioms U11Part.pulse
#check LocalCover.shear
#print axioms LocalCover.shear
#check LocalCover.patch
#print axioms LocalCover.patch
#check LocalCover.lower
#print axioms LocalCover.lower
#check LocalCover.neg
#print axioms LocalCover.neg
#check LocalCover.congr
#print axioms LocalCover.congr
#check D300Word.name_eq
#print axioms D300Word.name_eq
#check jobsLocal
#print axioms jobsLocal
#check patchLocal
#print axioms patchLocal
#check lowerLocal
#print axioms lowerLocal
#check negLocal
#print axioms negLocal
#check atQuotient
#print axioms atQuotient
#check fan
#print axioms fan
#check cut
#print axioms cut
#check patch
#print axioms patch
#check lower
#print axioms lower
#check neg
#print axioms neg
#check back
#print axioms back
end ReturnFocus.U11Sector
