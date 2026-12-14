import ShearGate
import SeedLower

/-!
The two-cell seed corrections actually route to the fixed physical
alphabet. Only ordinary letters occur, for every color. The result
controls length, not the random-access complexity of the chosen word.
-/
namespace ReturnFocus.ShearRoute

open SeedLower
open Locality
variable {p r E : Nat}

theorem raw_bound (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :
    ShearGate.cost (64+r) (3^p-1) * (24*(3^p+r)+7) ≤ 2^33 * 27^p := by
  let u := 3^p
  have hu : 0 < u := Nat.pow_pos (by decide)
  have bits : 64+r+(3^p-1)+1 ≤ 12*u := by omega
  have factor : 24*(3^p+r)+7 ≤ 271*u := by omega
  have h₁ : ShearGate.cost (64+r) (3^p-1) ≤ 119808*(12*u)^2 := by
    rw [ShearGate.cost_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bits 2)
  have eq : 119808*(12*u)^2 * (271*u) = (119808*12^2*271) * u^3 := by
    rw [Nat.mul_pow,show u^3 = u^2*u by rw [Nat.pow_succ]]
    ac_rfl
  have cub : u^3 = 27^p := by
    unfold u
    rw [← Nat.pow_mul,Nat.mul_comm p 3,Nat.pow_mul]
  have h := Nat.mul_le_mul h₁ factor
  rw [eq,cub] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide))

theorem coarse (p : Nat) : 2^33 * 27^p ≤ 2^(33+5*p) := by
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem sharp_general (j : Nat) (hp : 5*j ≤ p) : 2^j * 27^p ≤ 2^(5*p) := by
  obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le hp
  have reserve (j : Nat) : 2^j * 27^(5*j) ≤ 2^(5*(5*j)) := by
    rw [Nat.pow_mul 27,← Nat.mul_pow,← Nat.mul_assoc,Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (by decide) _
  have ha := reserve j
  have hb : 27^d ≤ 2^(5*d) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [he,Nat.pow_add 27,← Nat.mul_assoc,Nat.mul_add,Nat.pow_add 2]
  exact Nat.mul_le_mul ha hb

theorem sharp (hp : 165 ≤ p) : 2^33 * 27^p ≤ 2^(5*p) := sharp_general 33 hp

theorem routed (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (j : Job p) :
    ∃ u : List Op, u.length ≤ 2^33 * 27^p ∧ (∀ g ∈ u, Invariant.Ordinary g) ∧
      ∀ β x, Assembler.run (hardware p r) β u (Route.π p r x) =
        Route.π p r (BeforeAfter.emit (Carry.baseAssign p r hr hc) j x) := by
  have hn : 7 ≤ Carry.size (64+r) (3^p-1) := by unfold Carry.size Carry.rest; omega
  obtain ⟨w,hw,hv,he⟩ := ShearGate.compile_emit (Carry.baseAssign p r hr hc) hn j
  refine ⟨w.flatMap (Route.lower p r),?_,Route.word_ordinary p r w,?_⟩
  · exact Nat.le_trans (Route.word_size _ _ w)
      (Nat.le_trans (Nat.mul_le_mul_right _ hw) (raw_bound hr hc))
  · intro β x
    have h := Route.word_translation p r (Hooks p) β w hv x
    exact h.trans (congrArg (Route.π p r) (he x))

theorem shears_of_bound (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (h : 33+5*p ≤ E*p) : ∃ u, Shears E hr hc u := by
  let u := fun j => Classical.choose (routed hr hc j)
  refine ⟨u,fun j => ?_⟩
  obtain ⟨hl,ho,he⟩ := Classical.choose_spec (routed hr hc j)
  exact ⟨Nat.le_trans (Nat.le_trans hl (coarse p)) (Nat.pow_le_pow_right (by decide) h),ho,he⟩

theorem shears_exist (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hp : 33 ≤ p) (hE : 6 ≤ E) : ∃ u, Shears E hr hc u := by
  have h := Nat.mul_le_mul_right p hE
  exact shears_of_bound hr hc (by omega)

theorem shears6 (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hp : 33 ≤ p) : ∃ u, Shears 6 hr hc u :=
  shears_exist hr hc hp (Nat.le_refl _)

theorem shears7 (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hp : 20 ≤ p) : ∃ u, Shears 7 hr hc u :=
  shears_of_bound hr hc (by omega)

theorem shears5 (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hp : 165 ≤ p) : ∃ u, Shears 5 hr hc u := by
  let u := fun j => Classical.choose (routed hr hc j)
  refine ⟨u,fun j => ?_⟩
  obtain ⟨hl,ho,he⟩ := Classical.choose_spec (routed hr hc j)
  exact ⟨Nat.le_trans hl (sharp hp),ho,he⟩

/-- Exactly the non-selector part of Accessible. There is no assertion
that an arbitrary existential choice has a small address decoder. -/
theorem pieces5 {C D : Nat} (hC : 16 ≤ C) (hp : Hierarchy.lower C D 23 ≤ p)
    (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :
    ∃ (w : List (Task p r)) (u : Job p → List Op) (v : Task p r → List Op),
      Reduction.GoodCarry p r w ∧ Shears 5 hr hc u ∧ Terms 5 p r v := by
  have hp' : 165 ≤ p := by unfold Hierarchy.lower at hp; omega
  obtain ⟨w,hw⟩ := Reduction.has_carry p r
  obtain ⟨u,hu⟩ := shears5 hr hc hp'
  obtain ⟨v,hv⟩ := terms_exist hr (by omega) (by decide : 3 ≤ 5)
  exact ⟨w,u,v,hw,hu,hv⟩

#print axioms raw_bound
#print axioms sharp
#print axioms routed
#print axioms shears_exist
#print axioms shears6
#print axioms shears7
#print axioms shears5
#print axioms pieces5
end ReturnFocus.ShearRoute
