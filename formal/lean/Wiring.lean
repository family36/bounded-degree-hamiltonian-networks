import Std
/- Physical addressing and row-support accounting.
   No compiler-correctness or full-cycle assertion is assumed here. -/
namespace ReturnFocus.Wiring

/-- Ternary address, low digit first.  The terminal high digit is always 1. -/
def address : List Bool → Nat
  | [] => 1
  | b :: xs => b.toNat + 3 * address xs

theorem address_pos (xs : List Bool) : 0 < address xs := by
  induction xs with
  | nil => decide
  | cons b xs ih => rw [address]; omega

theorem address_fits (xs : List Bool) : address xs < 3^(xs.length + 1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [address, List.length_cons, Nat.pow_succ]
    have := Bool.toNat_le b
    omega

theorem address_inj : Function.Injective address := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [address] at h
      have := address_pos ys
      omega
  | cons b xs ih =>
    intro ys h
    cases ys with
    | nil =>
      simp only [address] at h
      have := address_pos xs
      omega
    | cons c ys =>
      simp only [address] at h
      have := Bool.toNat_le b
      have := Bool.toNat_le c
      have he : b.toNat = c.toNat := by omega
      have hbc : b = c := by cases b <;> cases c <;> simp_all
      have hh : xs = ys := ih (by omega)
      rw [hbc, hh]

theorem address_inside {p c : Nat} {x t : List Bool} (ht : t.length = c)
    (hp : x.length + c + 1 ≤ p) : address (x ++ t) < 3^p := by
  apply Nat.lt_of_lt_of_le (address_fits _)
  apply Nat.pow_le_pow_right (by decide)
  simpa [ht] using hp

theorem no_collision {x y t u : List Bool} (ht : t.length = u.length)
    (h : address (x ++ t) = address (y ++ u)) : x = y ∧ t = u := by
  have he := address_inj h
  have hh := congrArg List.length he
  simp only [List.length_append] at hh
  have hxy : x.length = y.length := by omega
  have hx := congrArg (List.take x.length) he
  rw [List.take_left, hxy, List.take_left] at hx
  subst y
  exact ⟨rfl, List.append_cancel_left he⟩

/-- One color simultaneously realizes all tables.  No cells are initialized. -/
theorem common_color (p c : Nat) (table : List Bool → List Bool → Bool) :
    ∃ β : Nat → Bool, (∀ i, 3^p ≤ i → β i = false) ∧
      ∀ x t : List Bool, t.length = c → x.length+c+1 ≤ p →
        β (address (x ++ t)) = table x t := by
  classical
  let marked := fun i : Nat =>
    ∃ x t : List Bool, t.length = c ∧ x.length+c+1 ≤ p ∧
      address (x ++ t) = i ∧ table x t = true
  refine ⟨fun i => if marked i then true else false, ?_, ?_⟩
  · intro i hi
    change (if marked i then true else false) = false
    apply ite_eq_right
    rintro ⟨x,t,ht,hp,rfl,_⟩
    exact Nat.not_lt_of_le hi (address_inside ht hp)
  · intro x t ht hp
    change (if marked (address (x ++ t)) then true else false) = table x t
    split
    next h =>
      obtain ⟨y,u,hu,_,he,hf⟩ := h
      obtain ⟨rfl,rfl⟩ := no_collision (hu.trans ht.symm) he
      exact hf.symm
    next h =>
      have hf : table x t ≠ true := fun hf => h ⟨x,t,ht,hp,rfl,hf⟩
      cases he : table x t <;> simp_all

def width (a : Nat) := 2 * 3^a
def period (a : Nat) := 3^(2*a+5)
def start (a l : Nat) := 3^a * (1+3*l)
def Tap (i a l : Nat) := ∃ k : Nat, i = start a l + period a * k

theorem start_lt {a l : Nat} (hl : l < width a) : start a l < period a := by
  unfold width at hl
  unfold start period
  rw [show 2*a+5 = a+(a+5) by omega, Nat.pow_add 3 a, Nat.pow_add 3 a 5]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have : 0 < 3^a := Nat.pow_pos (by decide)
  omega

theorem tap_site {a l p : Nat} (hl : l < width a) (hp : 2*a+5 ≤ p) :
    period a ∣ 3^p ∧ start a l < 3^p ∧ Tap (start a l) a l := by
  refine ⟨Nat.pow_dvd_pow 3 hp, Nat.lt_of_lt_of_le (start_lt hl)
    (Nat.pow_le_pow_right (by decide) hp), 0, ?_⟩
  simp

theorem tap_lead {i a l : Nat} (h : Tap i a l) :
    ∃ z : Nat, i = 3^a * (1+3*z) := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨l + 3^(a+4)*k, ?_⟩
  unfold start period
  rw [show 2*a+5 = a+((a+4)+1) by omega, Nat.pow_add 3 a, Nat.pow_succ]
  grind

theorem tap_not_larger {i a b l j : Nat} (x : Tap i a l) (y : Tap i b j) :
    ¬ a < b := by
  intro hab
  obtain ⟨z,hz⟩ := tap_lead x
  obtain ⟨w,hw⟩ := tap_lead y
  have hb : b = a + ((b-a-1)+1) := by omega
  rw [hb, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc] at hw
  have e := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3)) (hz.symm.trans hw)
  rw [Nat.mul_comm (3^(b-a-1)) 3, Nat.mul_assoc 3] at e
  omega

/-- No stack of new clock inputs at a ring position, even across layers. -/
theorem unique_tap {i a b l j : Nat} (hl : l < width a) (hj : j < width b)
    (x : Tap i a l) (y : Tap i b j) : a = b ∧ l = j := by
  have hab := tap_not_larger x y
  have hba := tap_not_larger y x
  have he : a = b := by omega
  subst b
  obtain ⟨k,hk⟩ := x
  obtain ⟨r,hr⟩ := y
  have h1 : i % period a = start a l := by
    rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (start_lt hl)]
  have h2 : i % period a = start a j := by
    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (start_lt hj)]
  have e := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3))
    (show 3^a * (1+3*l) = 3^a * (1+3*j) from h1.symm.trans h2)
  exact ⟨rfl,by omega⟩

theorem not_reserved {i a l : Nat} (ha : 0 < a) (h : Tap i a l) : 3 ∣ i := by
  obtain ⟨z,rfl⟩ := tap_lead h
  have hd : 3^1 ∣ 3^a := Nat.pow_dvd_pow _ ha
  rw [Nat.pow_one] at hd
  exact Nat.dvd_mul_right_of_dvd hd _


/-- Least nonzero ternary digit at position a has value r. -/
def Lead (i a r : Nat) : Prop := ∃ z : Nat, i = 3^a * (r + 3*z)
def Color (i r : Nat) : Prop := ∃ a : Nat, 0 < a ∧ Lead i a r

theorem lead_not_lt {i a b r t : Nat} (hr : 0 < r) (hr' : r < 3)
    (x : Lead i a r) (y : Lead i b t) : ¬ a < b := by
  intro hab
  obtain ⟨z,hz⟩ := x
  obtain ⟨w,hw⟩ := y
  have hb : b = a + ((b-a-1)+1) := by omega
  rw [hb, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc] at hw
  have e := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3)) (hz.symm.trans hw)
  rw [Nat.mul_comm (3^(b-a-1)) 3, Nat.mul_assoc 3] at e
  omega

theorem incompatible {i a b : Nat} (x : Lead i a 1) (y : Lead i b 2) : False := by
  have h1 := lead_not_lt (by decide) (by decide) x y
  have h2 := lead_not_lt (by decide) (by decide) y x
  have e : a = b := by omega
  subst b
  obtain ⟨z,hz⟩ := x
  obtain ⟨w,hw⟩ := y
  have hh := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3)) (hz.symm.trans hw)
  omega

theorem shift {i a r p : Nat} (x : Lead i a r) (h : a < p) (t : Nat) :
    Lead (i + 3^p*t) a r := by
  obtain ⟨z,rfl⟩ := x
  refine ⟨z + 3^(p-a-1)*t, ?_⟩
  have he : 3^p = 3^a * (3^(p-a-1)*3) := by
    rw [← Nat.pow_succ, ← Nat.pow_add, show a+(p-a-1).succ = p by omega]
  rw [he]
  grind

theorem unwrap {i a r p : Nat} (x : Lead (i % 3^p) a r) (hr : 0 < r) :
    Lead i a r := by
  have h : a < p := by
    obtain ⟨z,hz⟩ := x
    have hl := Nat.mul_le_mul_left (3^a) (show 1 ≤ r+3*z by omega)
    rw [Nat.mul_one, ← hz] at hl
    have hu := Nat.mod_lt i (Nat.pow_pos (by decide : 0 < 3) : 0 < 3^p)
    apply Classical.byContradiction
    intro h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show p ≤ a by omega)
    omega
  have y := shift x h (i / 3^p)
  rw [Nat.mod_add_div] at y
  exact y

/-- Two fixed colors select exactly one class modulo 3q; wrapping is explicit. -/
theorem selector {i k p : Nat} (hi : i < 3^p) (hk : 0 < k) (hp : k < p) :
    Color i 1 ∧ Color ((i + 3^k) % 3^p) 2 ↔ i % (3 * 3^k) = 3^k := by
  constructor
  · rintro ⟨⟨a,_,x⟩,⟨b,_,y⟩⟩
    have y' := unwrap y (by decide)
    have ha : a = k := by
      rcases Nat.lt_trichotomy a k with h|h|h
      · have v := shift x h 1
        rw [Nat.mul_one] at v
        exact (incompatible v y').elim
      · exact h
      · obtain ⟨z,hz⟩ := x
        have u : Lead (3^k) k 1 := ⟨0,by simp⟩
        have v := shift u h (1+3*z)
        rw [← hz, Nat.add_comm] at v
        exact (incompatible v y').elim
    subst a
    obtain ⟨z,hz⟩ := x
    have hpw : 0 < 3^k := Nat.pow_pos (by decide)
    rw [show i = 3^k + (3 * 3^k)*z by grind, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro h
    let z := i / (3 * 3^k)
    have hz : i = 3^k + 3 * 3^k * z := by
      have he := Nat.mod_add_div i (3 * 3^k)
      rw [h] at he
      exact he.symm
    have hq : 0 < 3^k := Nat.pow_pos (by decide)
    have hd : 3 * 3^k ∣ 3^p := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact Nat.pow_dvd_pow _ hp
    obtain ⟨t,ht⟩ := hd
    have hzt : z < t := Nat.lt_of_mul_lt_mul_left (a := 3*3^k) (by omega)
    have hlt := Nat.mul_le_mul_left (3 * 3^k) (show z+1 ≤ t by omega)
    rw [Nat.mul_add, Nat.mul_one] at hlt
    rw [Nat.mod_eq_of_lt (show i+3^k < 3^p by omega)]
    exact ⟨⟨k,hk,z,by grind⟩, ⟨k,hk,z,by grind⟩⟩

/-- List upper bound for supports; duplicates can only weaken this bound. -/
def Depends {I : Type} (f : (I → Bool) → Bool) (l : List I) :=
  ∀ x y, (∀ i ∈ l, x i = y i) → f x = f y

theorem flat_length {I J : Type} (letters : List J) (w : J → List I) (K : Nat)
    (hw : ∀ a, (w a).length ≤ K) :
    (letters.flatMap w).length ≤ letters.length * K := by
  induction letters with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hw a
    omega

theorem physical_row {I J : Type} (letters : List J) (clock : List I)
    (w : J → List I) (choose : (I → Bool) → J) (f : J → (I → Bool) → Bool)
    (hmem : ∀ x, choose x ∈ letters)
    (hclock : ∀ x y, (∀ i ∈ clock, x i = y i) → choose x = choose y)
    (hf : ∀ a, Depends (f a) (w a))
    (hw : ∀ a, (w a).length ≤ 24) :
    ∃ s, s.length ≤ clock.length + letters.length*24 ∧ Depends (fun x => f (choose x) x) s := by
  refine ⟨clock ++ letters.flatMap w, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add_left (flat_length letters w 24 hw) _
  · intro x y h
    have hc := hclock x y (fun i hi => h i (List.mem_append.mpr (.inl hi)))
    change f (choose x) x = f (choose y) y
    rw [hc]
    exact hf _ _ _ (fun i hi => h i (List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨_,hmem y,hi⟩))))

#print axioms selector
#print axioms physical_row

#print axioms common_color
#print axioms unique_tap
#print axioms not_reserved
end ReturnFocus.Wiring
