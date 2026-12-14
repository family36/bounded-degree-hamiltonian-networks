import Alphabet
import Assembler

/- Localized obligations for the 64-port construction. This theorem is
   conditional, not a proof of the missing code generation lemmas. -/
namespace ReturnFocus.Reduction
open ClockCycle
open ReturnFocus Assembler Bridge Locality OpCodes
open scoped Classical

abbrev tracked (V : Family Op) := canonical (wellFormed V)
abbrev W (p r : Nat) := Carry.size (64+r) (3^p-1)

theorem width_eq (p r : Nat) : W p r = 2*3^p+64+r := by
  have h : 0 < 3^p := Nat.pow_pos (by decide)
  unfold W Carry.size Carry.rest
  omega

/-- A carry schedule with the required semantics exists independently
    of its realization by a small-address physical word. -/
def GoodCarry (p r : Nat) (w : List (Carry.Leaf (64+r) (3^p-1))) : Prop :=
  w.length ≤ Carry.carryBudget (64+r) (3^p-1) ∧
  ∀ x, Carry.play w x = Carry.complete (64+r) (3^p-1) x

theorem has_carry (p r : Nat) : ∃ w, GoodCarry p r w :=
  Carry.compile_complete _ _

/-- Choose a good carry schedule that can actually be expanded. It is NOT
    enough to have an arbitrary element of has_carry, because clear access
    to each opcode and correct routing both have to be preserved.
    No equation for the full product appears among the input obligations. -/
def SeedPieces (V : Family Op) (C D : Nat) :=
  ∀ p r a, Hierarchy.lower C D 23 ≤ p → C*p ≤ Hierarchy.s a →
    2*Hierarchy.threshold D < a →
    ∀ (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)),
    ∃ (w : List (Carry.Leaf (64+r) (3^p-1)))
      (act : Act Op (W p r)) (emit : Macro (64+r) (3^p-1) → List Op)
      (π ρ : State (W p r) → State (W p r)),
      GoodCarry p r w ∧
      (∀ x, ρ (π x) = x) ∧ (∀ x, π (ρ x) = x) ∧
      (∀ β, act β .nop = id) ∧
      ((base w).flatMap emit).length ≤ 2^(Hierarchy.s a) ∧
      tracked V p r a (make (Hierarchy.s a) act .nop ((base w).flatMap emit)) ∧
      ∀ β g, g ∈ base w → ∀ x, Assembler.run act β (emit g) (π x) =
        π (Macro.eval (Carry.baseAssign p r hr hc) g x)

theorem seed_law {V : Family Op} {C D : Nat} (hC : 16 ≤ C)
    (h : SeedPieces V C D) : BaseLaw C D 23 (tracked V) := by
  intro p r a hp hs ha hr hc
  obtain ⟨w,act,emit,π,ρ,⟨hw,he⟩,hπ,hρ,hi,h2,hv,hu⟩ :=
    h p r a hp hs ha hr hc
  have h1 : (Carry.schedule (Carry.baseAssign p r hr hc) w).length ≤ 2^(Hierarchy.s a) := by
    rw [Carry.schedule_length]
    have hc' := Carry.carry_budget_bound p r hr hc
    have hl := Nat.mul_le_mul_right p hC
    have h5 : 5 ≤ p := by unfold Hierarchy.lower at hp; omega
    exact Nat.le_trans (by omega : w.length+3 ≤ 2^(14+6*p))
      (Nat.pow_le_pow_right (by decide) (by omega))
  let e := Carry.baseAssign p r hr hc
  have hm (x) : eval (Carry.indexed (Hierarchy.s a) (Carry.schedule e w)) x =
      Carry.enc e (increment _ (Carry.dec e x)) := by
    rw [Carry.eval_indexed _ _ h1,Carry.schedule,Carry.runOps,Carry.runOps,
      Carry.runOps_append,Carry.runOps_leaf,he]
    obtain ⟨q,hq⟩ := Ring.odd_power p
    exact Carry.rotated e ⟨q,by omega⟩ x
  have hx := assemble_seed e w act .nop emit π ρ hπ hρ h1 h2 hi hm hu
  rw [← width_eq p r]
  exact ⟨_,hv,hx⟩

/-- Two open *local* code generation tasks, not assumed global orbit,
    locality, common ROM existence, schedule or resource closure.
    In a full proof, V must encode the real layout and decoding invariant. -/
theorem remaining (V : Family Op) (C D : Nat) (hC : 16 ≤ C)
    (seed : SeedPieces V C D)
    (stage : PlanLaw dictionary D (tracked V)) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  two_laws (wellFormed V) C D (by omega) (seed_law hC seed) (plan_step stage)

#print axioms has_carry
#print axioms seed_law
#check remaining
#print axioms remaining
end ReturnFocus.Reduction
