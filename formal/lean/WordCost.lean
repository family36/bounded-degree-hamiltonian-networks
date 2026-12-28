import BeforeAfter

/-!
A uniform capacity for the logical schedule and for the physical seed
with independent per-job and per-leaf bounds. No list is evaluated at
the large endpoint. Its two code lengths are eliminated symbolically.
-/
namespace ReturnFocus.WordCost

def W : Nat := 184

def J (p : Nat) := 2^33 * 27^p

def V (p r : Nat) := 2496 * (24*(3^p+r)+7)

def budget (p r : Nat) := Carry.carryBudget (64+r) (3^p-1)

def physical (p r : Nat) :=
  1 + ((BeforeAfter.afterCode (3^p-1)).length +
       (BeforeAfter.beforeCode (3^p-1)).length) * J p + budget p r * V p r

def jobs (p : Nat) :=
  let n := 3^p-1
  n+(n+1)*n+n

theorem formula (p r : Nat) :
    physical p r = 1 + jobs p * J p + budget p r * V p r := by
  rw [physical, (BeforeAfter.lengths _).2, (BeforeAfter.lengths _).1]
  rfl

variable {p q r s : Nat}

theorem monotone (hp : p ≤ q) (hr : r ≤ s) :
    budget p r ≤ budget q s ∧ physical p r ≤ physical q s := by
  have h3 : 3^p ≤ 3^q := Nat.pow_le_pow_right (by decide) hp
  have hn : 3^p-1 ≤ 3^q-1 := by omega
  have hrest : Carry.rest (64+r) (3^p-1) ≤ Carry.rest (64+s) (3^q-1) := by
    unfold Carry.rest
    omega
  have hsize : Carry.size (64+r) (3^p-1) ≤ Carry.size (64+s) (3^q-1) :=
    Nat.succ_le_succ hrest
  have hbudget : budget p r ≤ budget q s :=
    Nat.mul_le_mul (Nat.add_le_add hn hrest)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsize 2))
  have hjobs : jobs p ≤ jobs q :=
    Nat.add_le_add (Nat.add_le_add hn (Nat.mul_le_mul (Nat.succ_le_succ hn) hn)) hn
  have hj : J p ≤ J q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp)
  have hv : V p r ≤ V q s := by unfold V; omega
  refine ⟨hbudget, ?_⟩
  rw [formula, formula q]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) (Nat.mul_le_mul hjobs hj))
    (Nat.mul_le_mul hbudget hv)

/-- The upper endpoint certifies the required width for these two bounds.
    This makes no claim of minimality for the realized words. -/
theorem endpoint :
    let t := 10*3^19-1
    2^(W-1) < physical 19 t ∧ physical 19 t ≤ 2^W ∧
    2^103 < budget 19 t + 3 ∧ budget 19 t + 3 ≤ 2^104 := by
  dsimp only
  rw [formula]
  decide

theorem capacity (hp : p ≤ 19) (hr : r < 10*3^p) :
    budget p r + 3 ≤ 2^W ∧ physical p r ≤ 2^W := by
  have h : 3^p ≤ 3^19 := Nat.pow_le_pow_right (by decide) hp
  have htop : r ≤ 10*3^19-1 := by omega
  obtain ⟨hl, he⟩ := monotone hp htop
  have hw : 2^104 ≤ 2^W := by decide
  exact ⟨Nat.le_trans (Nat.add_le_add hl (Nat.le_refl 3))
    (Nat.le_trans endpoint.2.2.2 hw), Nat.le_trans he endpoint.2.1⟩

theorem mask (hp : 7 ≤ p) : 10*3^p < 16*(2*3^p/3-64) := by
  have h : 3^7 ≤ 3^p := Nat.pow_le_pow_right (by decide) hp
  omega

theorem reserve (hp : 7 ≤ p) : W+64 ≤ 2*3^p :=
  Nat.le_trans (show W+64 ≤ 2*3^7 by decide)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hp))

#check W
#check J
#check V
#check budget
#check physical
#check jobs
#check BeforeAfter.lengths
#check formula
#check monotone
#check endpoint
#check capacity
#check mask
#check reserve
#print axioms W
#print axioms J
#print axioms V
#print axioms budget
#print axioms physical
#print axioms jobs
#print axioms BeforeAfter.lengths
#print axioms formula
#print axioms monotone
#print axioms endpoint
#print axioms capacity
#print axioms mask
#print axioms reserve

end ReturnFocus.WordCost
