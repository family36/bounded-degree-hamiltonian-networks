import D300PartitionShape
import D300Cert

namespace ReturnFocus.D300Part
open Locality (Op)
open Formula (Bits)
open D300Formula (Raw Reads)
open D300Word
open ShearScan (iOf zOf sOf qOf pathOf)
open GuardScan (Perm applyPerm path)
open SeedIndex (width)
open PaddedLeaf (leafWidth)
open ShearIndex (jobWidth)
open D300 (scanWidth Root)
variable {n p r a t T h : Nat}

/-- 3^p fits even in the reduced width with 10 spare high positions. -/
theorem power_bound (p : Nat) : 3^p ≤ 2^((7*p+3)/4) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [← Nat.pow_mul,Nat.mul_comm p 4,Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 3^4 ≤ 2^7) p)
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_fit (hp : 20 ≤ p) (hr : r < 10*3^p) :
    Route.n p r < 2^(scanWidth p) := by
  have hm := power_bound p
  have hg := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 5 ≤ p)
  rw [(positions p r).1,scanWidth,Nat.pow_add]
  omega

theorem depth_fit (hp : 20 ≤ p) (hr : r < 10*3^p) :
    depth p r ≤ scanWidth p :=
  (depth_exact _ _ _).mpr (Nat.le_of_lt (width_fit hp hr))

theorem poly (hp : 20 ≤ p) : 3^p < 2^(scanWidth p) := by
  have hm := power_bound p
  have hg := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ p)
  rw [scanWidth,Nat.pow_add]; omega

theorem root_digits (ha : Root p a t T) :
    T ≤ 6+4*t ∧ 2*T ≤ 6+4*t ∧ 4*t+3 ≤ 6+4*t ∧ scanWidth p ≤ Hierarchy.s a := by
  have hT := ha.bounds.2.2.2.2
  have hp := ha.size
  have hlow := ha.lower
  have ht : 3 ≤ t := by
    by_cases e : t ≤ 2
    · have he := Nat.pow_le_pow_right (by decide : 0 < 2) e
      have hl := ha.short.1
      unfold scanWidth at hl
      omega
    omega
  unfold scanWidth; omega

def asFin {m : Nat} (hm : 0 < m) (i : Nat) : Fin m :=
  if h : i < m then ⟨i,h⟩ else ⟨0,hm⟩

theorem asFin_eq {m : Nat} (hm : 0 < m) {i : Nat} (hi : i < m) :
    asFin hm i = ⟨i,hi⟩ := by rw [asFin,dite_eq_left hi]

/-- Lift the sector index checks out of lineAt and cutAt. -/
def command (hp : 20 ≤ p) (hr : r < 10*3^p) (k : Kind) (h c j y : Nat) : Op :=
  if hc : c < L p+1 then
    if hj : j < L p then shearAt hp hr h (job k ⟨c,hc⟩ ⟨j,hj⟩) y
    else .nop
  else .nop

theorem fan_command (hp : 20 ≤ p) (hr : r < 10*3^p) (h x : Nat) :
    sectionAt hp hr h x 1 =
      command hp hr .fan h 0 (x / jobWidth p h) (x % jobWidth p h) := by
  rw [sectionAt,lineAt,command,dite_eq_left (Nat.succ_pos _)]
  rfl

theorem back_command (hp : 20 ≤ p) (hr : r < 10*3^p) (h x : Nat) :
    sectionAt hp hr h x 6 =
      command hp hr .back h 0 (x / jobWidth p h) (x % jobWidth p h) := by
  rw [sectionAt,lineAt,command,dite_eq_left (Nat.succ_pos _)]
  rfl

theorem cut_command (hp : 20 ≤ p) (hr : r < 10*3^p) (h x : Nat) :
    sectionAt hp hr h x 2 =
      command hp hr .cut h (x / (J p*jobWidth p h))
        (x % (J p*jobWidth p h) / jobWidth p h) (x % (J p*jobWidth p h) % jobWidth p h) := by
  rw [sectionAt,cutAt,command]
  split <;> rfl

def ok (k : Kind) (p h c j y : Nat) := c < L p+1 ∧ j < L p ∧ on k p h y

theorem command_idle (hp : 20 ≤ p) (hr : r < 10*3^p) (k : Kind) (h c j y : Nat)
    (ho : ¬ ok k p h c j y) : command hp hr k h c j y = .nop := by
  rw [command]
  split
  next hc =>
    split
    next hj => exact inactive hp hr k h y _ _ (fun he => ho ⟨hc,hj,he⟩)
    next _ => rfl
  next _ => rfl

def destWrap (c j : Nat) := decide (c < j+1)
def srcWrap (c j : Nat) := decide (c < j)
def shiftBy (p : Nat) (b : Bool) : Int := if b then (L p + 1 : Nat) else 0

theorem modulo_eq {m c d : Nat} (hc : c < m) (hd : d ≤ m) :
    (((m-d+c)%m : Nat) : Int) = c - (d:Int) + (if c < d then (m : Int) else 0) := by
  by_cases he : c < d
  · rw [Nat.mod_eq_of_lt (by omega : m-d+c < m),ite_eq_left he]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ m-d+c),
      Nat.mod_eq_of_lt (by omega : m-d+c-m < m),ite_eq_right he]; omega

theorem cut_values (b : Bool) (c : Fin (L p+1)) (j : Fin (L p)) :
    let g := action .cut b c j
    (g.dst.val : Int) = c.val - (j.val:Int) - 1 + shiftBy p (destWrap c.val j.val) ∧
    (g.src.val : Int) = c.val - (j.val:Int) + shiftBy p (srcWrap c.val j.val) := by
  have e₁ := modulo_eq c.isLt (show j.val+1 ≤ L p+1 by omega)
  have e₂ := modulo_eq c.isLt (show j.val ≤ L p+1 by omega)
  have e₃ : L p-j.val-1+(c.val+1) = L p+1-(j.val+1)+c.val := by omega
  have e₄ : L p-j.val+(c.val+1) = L p+1-j.val+c.val := by omega
  have eq :
      (((L p-j.val-1+(c.val+1))%(L p+1) : Nat):Int) =
        c.val - (j.val:Int) - 1 + shiftBy p (destWrap c.val j.val) ∧
      (((L p-j.val+(c.val+1))%(L p+1) : Nat):Int) =
        c.val - (j.val:Int) + shiftBy p (srcWrap c.val j.val) := by
    rw [e₃,e₄,e₁,e₂]
    simp only [shiftBy,destWrap,srcWrap,decide_eq_true_eq]
    exact ⟨by omega, True.intro⟩
  cases b <;> exact eq

/-- All lookup fields are bit slices, including unbounded upper checks. -/
def jobExp (p h : Nat) := 2*h+2*p+25

theorem job_pow (p h : Nat) : jobWidth p h = 2^(jobExp p h) :=
  ShearIndex.jobWidth_two _ _

theorem row_pow (p h : Nat) : J p * jobWidth p h = 2^(2*p+jobExp p h) := by
  rw [J,job_pow,← Nat.pow_add]

theorem gate_raw {y : Bits n → Nat} (hy : Raw y) (p : Nat) :
    Raw (fun x => iOf p (y x)) ∧ Raw (fun x => zOf p (y x)) :=
  ⟨(hy.div (AlignedRoute.d p)).mod 12,hy.mod _⟩

theorem route_raw {y : Bits n → Nat} (hy : Raw y) (p h : Nat) :
    Raw (fun x => route p h (y x)) ∧ Raw (fun x => index p h (y x)) := by
  simp only [route,index,SeedV.width_two,SeedIndex.width_two]
  exact ⟨(hy.div _).mod _,(hy.div _).div _⟩

theorem pred_bound (p r : Nat) (hp : 20 ≤ p) (hr : r < 10*3^p) (z : Nat) :
    pred (depth p r) z < 2^(scanWidth p) :=
  Nat.lt_of_lt_of_le (GuardScan.pred_lt _ _ _)
    (Nat.pow_le_pow_right (by decide) (depth_fit hp hr))

#check cut_values
#check command_idle
#print axioms power_bound
#print axioms width_fit
#print axioms depth_fit
#print axioms poly
#print axioms root_digits
#print axioms fan_command
#print axioms back_command
#print axioms cut_command
#print axioms command_idle
#print axioms modulo_eq
#print axioms cut_values
#print axioms gate_raw
#print axioms route_raw
#print axioms pred_bound
end ReturnFocus.D300Part
