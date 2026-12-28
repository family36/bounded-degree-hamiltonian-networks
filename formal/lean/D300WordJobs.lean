import D300WordProduct

/- The three job arrays. Quotients keep all upper bits: an out-of-range
   row or index is rejected before the local job fields are used. -/
namespace ReturnFocus.D300Word
open Locality (Op)
open ShearIndex (jobWidth gateAt)
open ShearScan (sOf qOf pathOf iOf zOf)
open SeedLower (Job)
variable {p r m h : Nat}

def shearAt (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) (j : Job p) (a : Nat) :=
  AlignedRoute.lookup p r
    (gateAt (assign hp hr) j (sOf p h a) (qOf p h a)
      (GuardScan.path h (pathOf p h a)) (iOf p a)) (zOf p a)

theorem shear_at (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) (j : Job p)
    {a : Nat} (ha : a < jobWidth p h) :
    ((jobs hp hr h j)[a]?).getD .nop = shearAt hp hr h j a := by
  rw [jobs,ShearScan.job_at _ _ hr,ite_eq_left ha]
  rfl

theorem array {X : Type} {U : Nat} (f : X → List Op) (l : List X)
    (hl : l.length = m) (elem : Fin m → X)
    (he : ∀ i, l[i.val]? = some (elem i))
    (hu : 0 < U) (hf : ∀ x, (f x).length = U) (a : Nat) :
    ((l.flatMap f)[a]?).getD .nop =
      if hi : a / U < m then ((f (elem ⟨a/U,hi⟩))[a%U]?).getD .nop else .nop := by
  rw [SeedIndex.slot_read _ hf hu,SeedIndex.slot]
  split
  next hi =>
    have e : l[a/U]? = some (elem ⟨a/U,hi⟩) := he ⟨a/U,hi⟩
    rw [e]; rfl
  next hi =>
    rw [List.getElem?_eq_none (by omega)]; rfl

def lineAt (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat)
    (f : Fin (L p) → Job p) (a : Nat) :=
  if hi : a / jobWidth p h < L p then
    shearAt hp hr h (f ⟨a / jobWidth p h,hi⟩) (a % jobWidth p h)
  else Op.nop

theorem line_at (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat)
    (l : List (Job p)) (hl : l.length = L p) (f : Fin (L p) → Job p)
    (he : ∀ i, l[i.val]? = some (f i)) (a : Nat) :
    ((l.flatMap (jobs hp hr h))[a]?).getD .nop = lineAt hp hr h f a := by
  rw [array _ _ hl f he (job_pos _ _) (ShearIndex.job_length _ h hr),lineAt]
  split
  · exact shear_at hp hr h _ (Nat.mod_lt _ (job_pos _ _))
  · rfl

theorem front_at (hp : 20 ≤ p) (hr : r < 10*3^p) (h a : Nat) :
    (((SeedIndex.front (L p)).flatMap (jobs hp hr h))[a]?).getD .nop =
      lineAt hp hr h FanIndex.frontJob a :=
  line_at hp hr h _ (by rw [SeedIndex.front,BeforeAfter.guarded,List.length_map,
    BeforeAfter.fan_length]) _ FanIndex.front_hit _

theorem back_at (hp : 20 ≤ p) (hr : r < 10*3^p) (h a : Nat) :
    (((BeforeAfter.beforeCode (L p)).flatMap (jobs hp hr h))[a]?).getD .nop =
      lineAt hp hr h FanIndex.backJob a :=
  line_at hp hr h _ (BeforeAfter.lengths _).1 _ FanIndex.back_hit _

theorem row_at (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) (c : Fin (L p+1))
    {a : Nat} (ha : a < J p * jobWidth p h) :
    ((rows hp hr h c)[a]?).getD .nop = lineAt hp hr h (FanIndex.cutJob c) a := by
  have hj : L p ≤ J p := Nat.le_trans (Nat.sub_le _ _) (SeedLower.ternary_bound p)
  have hg := ShearIndex.job_length (assign hp hr) h hr
  have hl : (SeedIndex.line c).length = L p := by
    rw [SeedIndex.line,BeforeAfter.guarded,List.length_map,BeforeAfter.rewind_length]
  rw [rows,SeedIndex.row_read _ _ (positive hp) hj hg (job_pos _ _) _ _ ha]
  split
  · rw [← SeedIndex.slot_read _ hg (job_pos _ _)]
    exact line_at hp hr h _ hl _ (FanIndex.cut_hit c) _
  next e =>
    have e' : ¬ a / jobWidth p h < L p := by
      rw [Nat.div_lt_iff_lt_mul (job_pos _ _)]; exact e
    rw [lineAt,dite_eq_right e']; rfl

def cutAt (hp : 20 ≤ p) (hr : r < 10*3^p) (h a : Nat) :=
  if hc : a / (J p * jobWidth p h) < L p+1 then
    lineAt hp hr h (FanIndex.cutJob ⟨a / (J p * jobWidth p h),hc⟩) (a % (J p * jobWidth p h))
  else Op.nop

theorem cut_at (hp : 20 ≤ p) (hr : r < 10*3^p) (h a : Nat) :
    (((List.finRange (L p+1)).flatMap (rows hp hr h))[a]?).getD .nop = cutAt hp hr h a := by
  have hu := Nat.mul_pos (show 0 < J p from Nat.two_pow_pos _) (job_pos p h)
  have hj : L p ≤ J p := Nat.le_trans (Nat.sub_le _ _) (SeedLower.ternary_bound p)
  have hg := ShearIndex.job_length (assign hp hr) h hr
  have he (i : Fin (L p+1)) : (List.finRange (L p+1))[i.val]? = some (id i) := by
    rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]; rfl
  rw [array _ _ List.length_finRange id he hu
    (SeedIndex.row_length .nop _ (positive hp) hj hg),cutAt]
  split
  · exact row_at hp hr h _ (Nat.mod_lt _ hu)
  · rfl

#check cut_at
#print axioms shear_at
#print axioms array
#print axioms line_at
#print axioms front_at
#print axioms back_at
#print axioms row_at
#print axioms cut_at
end ReturnFocus.D300Word
