import U11Short
import D300Word
import D300Digits

/-!
Projection lemmas written against the concrete decoder. The upper
quotients intentionally retain all excess address bits. Their constant
comparisons therefore reject padded rows directly.
-/
namespace ReturnFocus.U11Formula
open Formula (Bits)
open D300Word (blockSize J)
open PaddedLeaf (leafWidth)
open ShearIndex (jobWidth)
open AlignedRoute (stride)
variable {n : Nat} {u : Bits n → Nat}

theorem Raw.section (hu : Raw u) (p : Nat) :
    Raw (fun x => u x / blockSize p) := hu.div _

theorem Raw.block (hu : Raw u) (p : Nat) :
    Raw (fun x => u x % blockSize p) := hu.mod _

theorem Raw.row (hu : Raw u) (p h : Nat) :
    Raw (fun x => u x / (J p * jobWidth p h)) := by
  rw [ShearIndex.jobWidth_two,J,← Nat.pow_add]
  exact hu.div _

theorem Raw.inRow (hu : Raw u) (p h : Nat) :
    Raw (fun x => u x % (J p * jobWidth p h)) := by
  rw [ShearIndex.jobWidth_two,J,← Nat.pow_add]
  exact hu.mod _

theorem Raw.job (hu : Raw u) (p h : Nat) :
    Raw (fun x => u x / jobWidth p h) := by
  rw [ShearIndex.jobWidth_two]
  exact hu.div _

theorem Raw.inJob (hu : Raw u) (p h : Nat) :
    Raw (fun x => u x % jobWidth p h) := by
  rw [ShearIndex.jobWidth_two]
  exact hu.mod _

theorem Raw.leaf (hu : Raw u) (p : Nat) :
    Raw (fun x => u x / leafWidth p) := by
  rw [SeedV.width_two]
  exact hu.div _

theorem Raw.tile (hu : Raw u) (h : Nat) :
    Raw (fun x => u x / SeedIndex.width h) := by
  rw [SeedIndex.width_two]
  exact hu.div _

theorem Raw.carryPath (hu : Raw u) (h : Nat) :
    Raw (fun x => u x % SeedIndex.width h) := by
  rw [SeedIndex.width_two]
  exact hu.mod _

theorem Raw.sOf (hu : Raw u) (p h : Nat) :
    Reads 0 (fun x => ShearScan.sOf p h (u x) = true) := hu _

theorem Raw.qOf (hu : Raw u) (p h : Nat) :
    Raw (fun x => ShearScan.qOf p h (u x)) := (hu.div _).mod _

theorem Raw.pathOf (hu : Raw u) (p h : Nat) :
    Raw (fun x => ShearScan.pathOf p h (u x)) := (hu.div _).mod _

theorem Raw.iOf (hu : Raw u) (p : Nat) :
    Raw (fun x => ShearScan.iOf p (u x)) := (hu.div _).mod _

theorem Raw.zOf (hu : Raw u) (p : Nat) :
    Raw (fun x => ShearScan.zOf p (u x)) := hu.mod _

theorem Raw.part (hu : Raw u) (p : Nat) :
    Raw (fun x => u x / stride p) := hu.div _

theorem Raw.off (hu : Raw u) (p : Nat) :
    Raw (fun x => u x % stride p) := hu.mod _

theorem Raw.even (hu : Raw u) :
    Reads 0 (fun x => u x % 2 = 0) := by
  apply (hu 0).neg.congr
  intro x
  simp [BinaryScan.bit]

theorem Raw.odd (hu : Raw u) :
    Reads 0 (fun x => u x % 2 = 1) := by
  apply (hu 0).congr
  intro x
  simp [BinaryScan.bit]

theorem Raw.eq_bit (hu : Raw u) (j : Nat) (b : Bool) :
    Reads 0 (fun x => BinaryScan.bit (u x) j = b) :=
  Reads.bit_eq (f:=fun x => BinaryScan.bit (u x) j) (hu j) b

#check Raw.section
#print axioms Raw.section
#check Raw.block
#print axioms Raw.block
#check Raw.row
#print axioms Raw.row
#check Raw.inRow
#print axioms Raw.inRow
#check Raw.job
#print axioms Raw.job
#check Raw.inJob
#print axioms Raw.inJob
#check Raw.leaf
#print axioms Raw.leaf
#check Raw.tile
#print axioms Raw.tile
#check Raw.carryPath
#print axioms Raw.carryPath
#check Raw.sOf
#print axioms Raw.sOf
#check Raw.qOf
#print axioms Raw.qOf
#check Raw.pathOf
#print axioms Raw.pathOf
#check Raw.iOf
#print axioms Raw.iOf
#check Raw.zOf
#print axioms Raw.zOf
#check Raw.part
#print axioms Raw.part
#check Raw.off
#print axioms Raw.off
#check Raw.even
#print axioms Raw.even
#check Raw.odd
#print axioms Raw.odd
#check Raw.eq_bit
#print axioms Raw.eq_bit
end ReturnFocus.U11Formula

namespace ReturnFocus.U11Digits
open Formula (Bits)
open ClockCycle
open U11Formula (Raw Reads)
open D300Word (blockSize L C J depth)
open D300 (Root scanWidth)
open ShearIndex (jobWidth)
open PaddedLeaf (leafWidth)
open AlignedRoute (stride)
variable {p r a t T n : Nat} {R : Bits n → Prop} {u : Bits n → Nat}

export D300Digits (clock_read ternary fits_width route_width route_steps)

theorem raw_short (hu : Raw u) (hp : 20 ≤ p)
    (h : ∀ x, R x → u x < 1024*3^p) : Short R p u :=
  ⟨hu,fun x hx => Nat.lt_trans (h x hx) (fits_width hp)⟩

/-- Common input bound for the shifts by 1, 2, and 4 in the offset
    comparisons. Up to four bit positions are available. -/
theorem shift_short (hu : Raw u) (hp : 20 ≤ p)
    (h : ∀ x, R x → u x < 64*3^p) {j : Nat} (hj : j ≤ 4) :
    Short R p (fun x => u x * 2^j) := by
  apply raw_short (hu.mul _) hp
  intro x hx
  have e := Nat.mul_le_mul_left (u x) (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have := h x hx
  omega

theorem pred_short (hu : Raw u) (hp : 20 ≤ p) (hr : r < 10*3^p) :
    Short R p (fun x => Decoder.predicate (GuardScan.path (depth p r) (u x))) := by
  exact ⟨hu.predicate _,fun x _ => Nat.lt_of_lt_of_le (GuardScan.pred_fits _ _ x)
    (Nat.pow_le_pow_right (by decide) (route_width hp hr).2.2)⟩

export D300Digits (wide_clock)

theorem raw_bound {f : Bits (Hierarchy.s a) → Nat} (hu : Raw f) (root : Root p a t T)
    {c : Nat} (hc : c ≤ 1024*3^p) :
    Reads (6+U11Formula.g t) (fun x => f x < c) :=
  (hu.lt_const root.long.1 (Nat.le_trans hc (wide_clock root))).raise (two_long root)

theorem raw_eq {f : Bits (Hierarchy.s a) → Nat} (hu : Raw f) (root : Root p a t T)
    (c : Nat) : Reads (6+U11Formula.g t) (fun x => f x = c) :=
  (hu.eq_const root.long.1 c).raise (by have := two_long root; omega)

theorem not_leaf {f : Bits (Hierarchy.s a) → Nat} (hu : Raw f) (root : Root p a t T) :
    Reads T (fun x => f x < leafWidth p) := by
  rw [SeedV.width_two]
  exact hu.lt_pow root.long.1 _

export D300Digits (part_range)

#check clock_read
#print axioms clock_read
#check ternary
#print axioms ternary
#check fits_width
#print axioms fits_width
#check route_width
#print axioms route_width
#check route_steps
#print axioms route_steps
#check raw_short
#print axioms raw_short
#check shift_short
#print axioms shift_short
#check pred_short
#print axioms pred_short
#check wide_clock
#print axioms wide_clock
#check raw_bound
#print axioms raw_bound
#check raw_eq
#print axioms raw_eq
#check not_leaf
#print axioms not_leaf
#check part_range
#print axioms part_range
end ReturnFocus.U11Digits
