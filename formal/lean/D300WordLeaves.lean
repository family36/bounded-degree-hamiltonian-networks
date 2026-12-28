import D300WordJobs

/- Literal address formula for sections 3,4,5. The table is looked up
   before the pins are renamed. The low NOT is a single real leaf. -/
namespace ReturnFocus.D300Word
open Locality (Op)
open SeedLower (Task)
open PaddedLeaf (leafWidth)
open ShearScan (iOf zOf)
open SeedIndex (width)
open Decoder (predicate label)
variable {p r h : Nat}

def localGate (p r : Nat) (i : Nat) : Task p r → AlignedRoute.Slot p r
  | .three w (j,v) =>
    let a := lowerPins (enough p r) w j
    ((Leaf.lower (Leaf.gated Leaf.three v a.sel.f))[i]?).map
      (CarryLeaf.rename (a.sel.pin a.spare))
  | .four u (j,v) =>
    let a := patchPins (ShearIndex.enough r) u j
    ((Leaf.lower (Leaf.gated Leaf.four v a.sel.f))[i]?).map
      (CarryLeaf.rename (a.sel.pin a.spare))
  | .lowNOT => if i = 0 then some (.neg 0) else none

theorem local_eq (l : Task p r) (i : Nat) :
    (raw p r l)[i]? = localGate p r i l := by
  cases l with
  | three w u =>
    let a := lowerPins (enough p r) w u.1
    exact PinnedLeaf.installed_at (CarryLeaf.Triple.layout w) u.2 a.sel a.spare _
  | four w u =>
    let a := patchPins (ShearIndex.enough r) w u.1
    exact PinnedLeaf.installed_at (CarryLeaf.Quad.layout _ w) u.2 a.sel a.spare _
  | lowNOT => cases i <;> simp [raw,localGate]

def leafAt (p r a : Nat) (l : Task p r) : Op :=
  AlignedRoute.lookup p r (localGate p r (iOf p a) l) (zOf p a)

theorem leaf_at (hr : r < 10*3^p) (l : Task p r) (a : Nat) :
    ((physical p r l)[a%leafWidth p]?).getD .nop = leafAt p r a l := by
  have hi : iOf p a < 2^12 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hz : zOf p a < 2^(AlignedRoute.d p) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq : iOf p a * 2^(AlignedRoute.d p) + zOf p a = a % leafWidth p := by
    rw [leafWidth,Nat.mul_comm (2^12),Nat.mod_mul,iOf,zOf,Nat.add_comm,
      Nat.mul_comm (a / 2^(AlignedRoute.d p) % 2^12)]
  rw [physical,← eq,PaddedLeaf.render_read hr _ hi hz,PaddedLeaf.opAt,local_eq]; rfl

def patchAt (p r h a : Nat) : Option (Task p r) :=
  if hi : a / width h < L p then
    let t := GuardScan.path h (a % width h)
    some (.four ⟨a/width h,hi⟩ (predicate t,label Carry.patchFrame t))
  else none

theorem patch_at (p r h a : Nat) : (patches p r h)[a]? = patchAt p r h a := by
  rw [patchAt]
  split
  next hi =>
    have hu := Nat.mod_lt a (path_pos h)
    have he := SeedIndex.rising_read (k:=64+r) (Nat.le_refl (L p))
      ⟨a / width h,hi⟩ hi hu
    have eq : a / width h * width h + a % width h = a := by
      rw [Nat.mul_comm,Nat.div_add_mod]
    change (patches p r h)[a / width h * width h + a % width h]? = _ at he
    have e := GuardScan.tree_at_lt Carry.patchFrame h (a % width h) 0
      (by rw [← SeedIndex.width_two]; exact hu)
    rw [eq] at he
    rw [he,SeedIndex.patchWord,List.getElem?_map,e,Nat.zero_add]; rfl
  next hi =>
    exact List.getElem?_eq_none (by
      rw [patches,SeedIndex.rising_length]
      exact (Nat.le_div_iff_mul_le (path_pos h)).mp (Nat.le_of_not_gt hi))

theorem desc {u c : Nat} (hu : u < c) :
    (c-1-u)+1 ≤ c ∧ u+(c-1-u)+1 = c := by omega

def lowerAt (p r h a : Nat) : Option (Task p r) :=
  if hi : a / width h < C p r then
    let t := GuardScan.path h (a % width h)
    let v := C p r - 1 - a / width h
    let w := SeedIndex.win (64+r) (L p) v (desc hi).1
    some (.three w (predicate t,label Carry.carryFrame t))
  else none

theorem lower_at (p r h a : Nat) : (lowers p r h)[a]? = lowerAt p r h a := by
  rw [lowerAt]
  split
  next hi =>
    have hu := Nat.mod_lt a (path_pos h)
    let v := C p r - 1 - a / width h
    have hv : v+1 ≤ C p r := (desc hi).1
    have he := SeedIndex.falling_read (Nat.le_refl (C p r)) hv
      (desc hi).2 hu
    have e := GuardScan.tree_at_lt Carry.carryFrame h (a % width h) 0
      (by rw [← SeedIndex.width_two]; exact hu)
    rw [Nat.mul_comm (a / width h),Nat.div_add_mod] at he
    rw [lowers,he,SeedIndex.lowerWord,List.getElem?_map,e,Nat.zero_add]; rfl
  next hi =>
    exact List.getElem?_eq_none (by
      rw [lowers,SeedIndex.falling_length]
      exact (Nat.le_div_iff_mul_le (path_pos h)).mp (Nat.le_of_not_gt hi))

def carryAt (p r a : Nat) (f : Nat → Option (Task p r)) : Op :=
  ((f (a / leafWidth p)).map (leafAt p r a)).getD .nop

theorem carry_at (hr : r < 10*3^p) (a : Nat) (l : List (Task p r))
    (f : Nat → Option (Task p r)) (e : ∀ i, l[i]? = f i) :
    ((l.flatMap (physical p r))[a]?).getD .nop = carryAt p r a f := by
  rw [SeedIndex.slot_read _ (physical_length hr) (leaf_pos p),SeedIndex.slot,carryAt,e]
  cases f (a / leafWidth p) with
  | none => rfl
  | some w => exact leaf_at hr w a

theorem patches_at (hr : r < 10*3^p) (h a : Nat) :
    (((patches p r h).flatMap (physical p r))[a]?).getD .nop =
      carryAt p r a (patchAt p r h) :=
  carry_at hr a _ _ (patch_at _ _ _)

theorem lowers_at (hr : r < 10*3^p) (h a : Nat) :
    (((lowers p r h).flatMap (physical p r))[a]?).getD .nop =
      carryAt p r a (lowerAt p r h) :=
  carry_at hr a _ _ (lower_at _ _ _)

def notAt (p r a : Nat) : Op :=
  if a < leafWidth p then leafAt p r a .lowNOT else .nop

theorem not_at (hr : r < 10*3^p) (a : Nat) :
    ((physical p r .lowNOT)[a]?).getD .nop = notAt p r a := by
  rw [notAt]
  split
  next ha => simpa only [Nat.mod_eq_of_lt ha] using leaf_at hr .lowNOT a
  next ha => rw [List.getElem?_eq_none (by rw [physical_length hr]; omega)]; rfl

#check patches_at
#check lowers_at
#print axioms local_eq
#print axioms leaf_at
#print axioms patch_at
#print axioms lower_at
#print axioms carry_at
#print axioms patches_at
#print axioms lowers_at
#print axioms not_at
end ReturnFocus.D300Word
