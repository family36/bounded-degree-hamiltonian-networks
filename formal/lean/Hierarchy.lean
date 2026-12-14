import Std

/- Arithmetic closure of the clock hierarchy, independently of an implementation.
   No asymptotic notation and no assumed capacity or stopping inequalities. -/
namespace ReturnFocus.Hierarchy

def s (a : Nat) := 2 * 3^a
def threshold (D : Nat) := 25 * D + 5
def budget (D a : Nat) := 2 ^ (D * (2*a+1)^2)

theorem linear (k : Nat) : k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem cube {k : Nat} (h : 5 ≤ k) : k^3 ≤ 3^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have ih' := ih hk
      have h1 : 5*k ≤ k^2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul_right _ hk
      have h2 : 5*k^2 ≤ k^3 := by
        rw [show k^3 = k*k^2 by grind]
        exact Nat.mul_le_mul_right _ hk
      rw [Nat.pow_succ 3 k, show (k+1)^3 = k^3 + 3*k^2 + 3*k + 1 by grind]
      omega
    · have : k = 4 := by omega
      subst k; decide

theorem budget_fits {D a : Nat} (ha : 2 * threshold D ≤ a) :
    budget D a ≤ 2^(s (a/2)) := by
  let k := a/2
  have hk : 25*D+5 ≤ k := by unfold threshold at ha; omega
  have ht : 2*a+1 ≤ 7*k := by omega
  have hc := cube (k := k) (by omega)
  have h1 := Nat.mul_le_mul_left D (Nat.pow_le_pow_left ht 2)
  have h2 := Nat.mul_le_mul_right (k^2) (show 49*D ≤ 2*k by omega)
  rw [show 49*D*k^2 = D*(7*k)^2 by grind, show 2*k*k^2 = 2*k^3 by grind] at h2
  apply Nat.pow_le_pow_right (by decide)
  change D * (2*a+1)^2 ≤ 2 * 3^k
  omega

theorem clock_bits (a : Nat) : s a ≤ 2^(2*a+1) := by
  have h := Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) a
  rw [← Nat.pow_mul] at h
  unfold s
  rw [Nat.pow_succ]
  omega

/-- Any fixed polynomial cost fits the common budget with a fixed D. -/
theorem poly_cost {K d D : Nat} (h : K+d ≤ D) (a : Nat) :
    K * (s a)^d ≤ budget D a := by
  have h1 := Nat.mul_le_mul (Nat.le_of_lt (linear K)) (Nat.pow_le_pow_left (clock_bits a) d)
  rw [← Nat.pow_mul, ← Nat.pow_add] at h1
  apply Nat.le_trans h1
  apply Nat.pow_le_pow_right (by decide)
  let b := 2*a+1
  have hb : 1 ≤ b := by omega
  have h2 := Nat.mul_le_mul_left b hb
  rw [Nat.mul_one, ← Nat.pow_two] at h2
  have h3 := Nat.mul_le_mul h h2
  have h4 := Nat.mul_le_mul_left K hb
  rw [Nat.mul_one] at h4
  rw [Nat.add_mul, Nat.mul_comm d b] at h3
  change K+b*d ≤ D*b^2
  omega

theorem first_cost {D a t : Nat} (ht : t ≤ 2*a+1) :
    2^(D * t^2) ≤ budget D a :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))

theorem next_small {a : Nat} (ha : 1 ≤ a) : 3 * s (a/2) ≤ s a := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show a/2+1 ≤ a by omega)
  rw [Nat.pow_succ] at h
  unfold s
  omega

theorem next_square (a : Nat) : (s (a/2))^2 ≤ 2*s a := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show a/2+a/2 ≤ a by omega)
  rw [Nat.pow_add, ← Nat.pow_two] at h
  unfold s
  rw [Nat.mul_pow]
  omega

/-- A concrete recursion, recording every step, including all wire and budget checks.
    The root does not use ROM; every later level has room even if it is the final one. -/
inductive Schedule (D p c : Nat) : Nat → List Nat → Prop
  | stop (a : Nat) (lo : threshold D ≤ a) (hi : a < 2 * threshold D) :
      Schedule D p c a [a]
  | step (a : Nat) (tail : List Nat) (large : 2 * threshold D ≤ a)
      (periodFits : 2*a+5 ≤ p) (regionFits : s (a/2)+c+1 ≤ p)
      (cost : budget D a ≤ 2^(s (a/2)))
      (rec : Schedule D p c (a/2) tail) : Schedule D p c a (a::tail)

theorem chain {a D p c : Nat} (lo : threshold D ≤ a) (size : 2*a+5 ≤ p)
    (region : s (a/2)+c+1 ≤ p) :
    ∃ l, Schedule D p c a l ∧ (l.map s).sum ≤ 2*s a ∧
      (∀ b ∈ l, b ≤ a) ∧ l.Nodup ∧
      ∃ last ∈ l, (∀ b ∈ l, last ≤ b) ∧ s last ≤ s (2*threshold D) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a < 2 * threshold D
    · refine ⟨[a], .stop a lo h, ?_, ?_, ?_, a, by simp, ?_, ?_⟩
      · simp; omega
      · simp
      · simp
      · simp
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h))
    have ha : 1 ≤ a := by unfold threshold at lo; omega
    have hn := next_small ha
    have hsz : s (a/2/2) ≤ s (a/2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨l,hl,hs,hu,hd,b,hb,hmin,hsb⟩ := ih (a/2) (by omega)
      (by omega) (by omega) (by omega)
    have he : a ∉ l := by intro hh; have := hu a hh; omega
    refine ⟨a::l,.step a l (by omega) size region (budget_fits (by omega)) hl,
      ?_, ?_, List.nodup_cons.mpr ⟨he,hd⟩, b, List.mem_cons_of_mem _ hb, ?_,hsb⟩
    · rw [List.map_cons, List.sum_cons]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.le_refl _
      · have := hu x hx; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · have := hu b hb; omega
      · exact hmin x hx


theorem sandwich {B N : Nat} (hB : 1 ≤ B) (hN : B ≤ N) :
    ∃ k, B * 3^k ≤ N ∧ N < B * 3^(k+1) := by
  have hkill : N < B * 3^N := by
    have ht := Nat.mul_le_mul hB (Nat.pow_le_pow_left (by decide : 2 ≤ 3) N)
    rw [Nat.one_mul] at ht
    exact Nat.lt_of_lt_of_le (linear N) ht
  suffices H : ∀ u : Nat, N < B*3^u → ∃ k, B*3^k ≤ N ∧ N < B*3^(k+1) from H N hkill
  intro u
  induction u with
  | zero => simp; omega
  | succ u ih =>
    intro he
    by_cases h : B*3^u ≤ N
    · exact ⟨u,h,he⟩
    exact ih (by omega)

def lower (C D c : Nat) := s (2*threshold D) + 27*C + 2*c + 20

theorem base {p C D c : Nat} (hC : 1 ≤ C) (hp : lower C D c ≤ p) :
    ∃ a, 2*threshold D < a ∧ C*p ≤ s a ∧ s a < 3*(C*p) ∧
      2*a+5 ≤ p ∧ s (a/2)+c+1 ≤ p := by
  unfold lower at hp
  have hcp := Nat.mul_le_mul_right p hC
  rw [Nat.one_mul] at hcp
  obtain ⟨b,hl,hu⟩ := sandwich (B := 2) (N := C*p-1) (by decide) (by omega)
  let a := b+1
  have hbound : C*p ≤ s a := by unfold s a; omega
  have ht : s a < 3*(C*p) := by
    unfold s a
    rw [Nat.pow_succ]
    omega
  have ha : 2*threshold D < a := by
    apply Classical.byContradiction
    intro h
    have hv : s a ≤ s (2*threshold D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have ha5 : 5 ≤ a := by unfold threshold at ha; omega
  have hc := cube ha5
  have h1 := Nat.mul_le_mul_right (a^2) (show 1 ≤ a by omega)
  rw [Nat.one_mul, show a*a^2 = a^3 by grind] at h1
  have h2 := Nat.mul_le_mul_right p (show 27*C ≤ p by omega)
  rw [Nat.mul_assoc, ← Nat.pow_two] at h2
  have h3 := next_square a
  have h4 := Nat.pow_le_pow_left (show 2*a+5 ≤ 3*a by omega) 2
  rw [Nat.mul_pow] at h4
  have h5 : (2*a+5)^2 ≤ p^2 := by unfold s at ht; omega
  have h6 : (2*s (a/2))^2 ≤ p^2 := by rw [Nat.mul_pow]; omega
  have hs1 : 2*a+5 ≤ p := by
    apply Classical.byContradiction
    intro hn
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left (by omega : p < 2*a+5) (by decide : 2 ≠ 0))) h5
  have hs2 : 2*s (a/2) ≤ p := by
    apply Classical.byContradiction
    intro hn
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left (by omega : p < 2*s (a/2)) (by decide : 2 ≠ 0))) h6
  exact ⟨a,ha,hbound,ht,hs1,by omega⟩

/-- The capacity and noninitialized suffix count are for EVERY sufficiently large n.
    The only parameters are the layout constant C, the common cost exponent D, and tag length c. -/
theorem all_dimensions (C D c n : Nat) (hC : 1 ≤ C)
    (hn : 4 * 3^(lower C D c) ≤ n) :
    ∃ p a l r, lower C D c ≤ p ∧ 4 * 3^p ≤ n ∧ n < 12 * 3^p ∧ C*p ≤ s a ∧
      2*threshold D < a ∧ Schedule D p c a l ∧ l.Nodup ∧
      (∃ last ∈ l, (∀ b ∈ l, last ≤ b) ∧ s last ≤ s (2*threshold D)) ∧
      2 * 3^p + 64 + (l.map s).sum + r = n ∧
      r < 10 * 3^p ∧ 10 * 3^p < 16 * (2 * 3^p / 3 - 64) := by
  have hpos : 0 < 3^(lower C D c) := Nat.pow_pos (by decide)
  obtain ⟨p,hpl,hpu⟩ := sandwich (B := 4) (N := n) (by decide) (by omega)
  have hp : lower C D c ≤ p := by
    have hq : 3^(lower C D c) < 3^(p+1) := by omega
    apply Classical.byContradiction
    intro h
    have hq' := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show p+1 ≤ lower C D c by omega)
    omega
  rw [Nat.pow_succ] at hpu
  obtain ⟨a,ha,hs0,hs1,hsize,hreg⟩ := base hC hp
  obtain ⟨l,hl,hs,_,hd,he⟩ := chain (D := D) (by omega) hsize hreg
  have hp' : 7 ≤ p := by unfold lower at hp; omega
  have hm : 3^7 ≤ 3^p := Nat.pow_le_pow_right (by decide) hp'
  have hx := Nat.mul_le_mul_right p (show 27*C ≤ p by unfold lower at hp; omega)
  rw [Nat.mul_assoc, ← Nat.pow_two] at hx
  have hy := Nat.mul_le_mul_right (p^2) (show 1 ≤ p by omega)
  rw [Nat.one_mul, show p*p^2 = p^3 by grind] at hy
  have hz := cube (k:=p) (by omega)
  let r := n - (2 * 3^p + 64 + (l.map s).sum)
  refine ⟨p,a,l,r,hp,hpl,by omega,hs0,ha,hl,hd,he,?_,?_,?_⟩
  · unfold r; omega
  · unfold r; omega
  · omega

#print axioms all_dimensions

#print axioms chain
#print axioms poly_cost
#print axioms first_cost
end ReturnFocus.Hierarchy
