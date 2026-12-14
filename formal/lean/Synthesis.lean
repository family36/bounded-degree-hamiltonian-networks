import Light
import FixedHeavy
import MoveHeavy
import PortGate
import FormulaMachine
import RomHW
import ShearRoute

/- Physical synthesis, except for the initial small-address lookup.
   Both lookup devices are programs in the same alphabet. -/
namespace ReturnFocus.Synthesis
open ClockCycle
open ReturnFocus Dispatch Locality PhysicalRing OpCodes Invariant Assembler Bridge PortControl
open scoped Classical
variable {p k r b K E a : Nat}

theorem query (hE : 44 ≤ E) (hK : 14+2*K*(K+1) ≤ E) : Query K E := by
  intro p r a k b sz t P hr _ _ g z
  have hs : 0 < Hierarchy.s a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  by_cases h : Simple K a P.name
  · obtain ⟨w,hw,ho,he⟩ := FormulaMachine.simple_machine_tight K a h g z
    refine ⟨w,⟨Nat.le_trans hw ?_,ho⟩,?_⟩
    · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hK)
    · intro β _ i y
      have hh := he sz (grow a t) β i y
      rw [toggle_eq] at hh
      exact hh
  · have hp : Hierarchy.s a+23+1 ≤ p :=
      hr.2.resolve_left (fun hh => h hh.2)
    obtain ⟨w,hw,ho,he⟩ := RomHW.query (Hierarchy.s a) hs g z
    refine ⟨w,⟨Nat.le_trans hw (pow_cost (c:=20) (d:=2) (by omega) a),ho⟩,?_⟩
    intro β ht i y
    have hh := he p r k b sz (grow a t) P hp β (ht.resolve_left h) i y
    rw [toggle_eq] at hh
    exact hh

theorem heavy (hE : 44 ≤ E) (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) (c : Option Port) (u : Heavy) :
    Pulse E a sz t (.heavy c u) := by
  have h : 0 < p := by omega
  apply from_bare hE
  cases u with
  | ringMirror side => exact FixedHeavy.bare_mirror sz t h side
  | tapeMirror side => exact MoveHeavy.bare_tape sz t side
  | digitMirror side => exact FixedHeavy.bare_digits sz t h side
  | digitSwap => exact FixedHeavy.bare_swap sz t h
  | rom => exact FixedHeavy.bare_rom sz t h
  | bulk => exact MoveHeavy.bare_bulk sz t hf ha hp
  | exchange second x y => exact FixedHeavy.bare_exchange sz t h second x y

theorem identity (sz : b = dim p k r) (t : Taps p k) : Pulse E a sz t .nop := by
  refine ⟨0,[],⟨Nat.zero_le _,by simp⟩,?_,?_⟩
  · intro β
    rw [nop]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro β i y
    rw [nop]
    unfold controlled
    split <;> rfl

/-- For clarity: an initial physical word with the correct product,
    cost, and wake-up convention ALREADY exists, without assuming
    any address test. This is not by itself a bounded-degree family. -/
theorem initial {C D : Nat} (hC : 16 ≤ C) (hp : Hierarchy.lower C D 23 ≤ p)
    (hs : C*p ≤ Hierarchy.s a)
    (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :
    ∃ (l : List Op) (enc dec : State (Reduction.W p r) → State (Reduction.W p r)),
      l.length ≤ 2^(Hierarchy.s a) ∧
      (∀ i : Fin (2^(Hierarchy.s a)),
        legal (l[i.val]?.getD .nop) ∧ (l[i.val]?.getD .nop = .ring ↔ i.val = 0)) ∧
      (∀ x, dec (enc x) = x) ∧ (∀ x, enc (dec x) = x) ∧
      ∀ β y, eval (interp (make (Hierarchy.s a) (SeedLower.hardware p r) .nop l) β) y =
        enc (increment _ (dec y)) := by
  obtain ⟨w,u,v,hw,hu,hv⟩ := ShearRoute.pieces5 hC hp hr hc
  have hp' : 14 ≤ p := by unfold Hierarchy.lower at hp; omega
  have h2 := SeedLower.size_seed hu hv hw hp' hC hs
  let e := Carry.baseAssign p r hr hc
  have h1 : (Carry.schedule e w).length ≤ 2^(Hierarchy.s a) := by
    rw [Carry.schedule_length]
    have hx := Carry.carry_budget_bound p r hr hc
    have hl := Nat.mul_le_mul_right p hC
    have hg := hw.1
    exact Nat.le_trans (by omega : w.length+3 ≤ 2^(14+6*p))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hm (x) : eval (Carry.indexed (Hierarchy.s a) (Carry.schedule e w)) x =
      Carry.enc e (increment _ (Carry.dec e x)) := by
    rw [Carry.eval_indexed _ _ h1,Carry.schedule,Carry.runOps,Carry.runOps,
      Carry.runOps_append,Carry.runOps_leaf,hw.2]
    obtain ⟨q,hq⟩ := Ring.odd_power p
    exact Carry.rotated e ⟨q,by omega⟩ x
  obtain ⟨enc,dec,h1',h2',he⟩ := assemble_seed e w (SeedLower.hardware p r) .nop
    (SeedLower.emit u v) (Route.π p r) (Route.ρ p r) (Route.ρπ p r) (Route.πρ p r)
    h1 h2 (nop _ _) hm (fun β g _ => SeedLower.macro_eval hu hv β g)
  refine ⟨_,enc,dec,h2,?_,h1',h2',he⟩
  obtain ⟨tail,hx,ht⟩ := SeedLower.tail_plain hu hv w
  rw [hx]
  exact zero_only _ ht

theorem gates (hE : 44 ≤ E) : Gates E := by
  intro p r a k b sz t hf ha hp g hg
  have h := Light.gates hE p r a k b sz t hf ha hp
  cases g with
  | nop => exact identity sz t
  | flip u => exact h _ trivial hg
  | cnot v u => exact h _ trivial hg
  | toffoli v w u => exact h _ trivial hg
  | swap v u => exact h _ trivial hg
  | portEdge v => exact PortGate.pulse hE sz t hp v
  | heavy c u => exact heavy hE sz t hf ha hp c u
  | ring => exact False.elim (hg.1 rfl)

def exponent (K : Nat) := 44 + (14+2*K*(K+1))
def charge (K : Nat) := 22 + exponent K

/-- No implementation hypothesis for any stage. -/
theorem stages (K : Nat) : Blocks K (charge K) := by
  have he : 44 ≤ exponent K := Nat.le_add_right _ _
  exact Dispatch.blocks he (Nat.le_refl _) (query he (Nat.le_add_left _ _)) (gates he)

/-- Only one additional witness is needed. Its point is that the
    seed word and its width-bounded predicate decoder must coincide. -/
theorem remaining (K U C : Nat) (hC : 16 ≤ C) (hu : 11+U ≤ C)
    (seed : SeedLower.Accessible K U C (charge K)) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  SeedLower.remaining _ _ _ _ hC hu seed (stages K)

#print axioms query
#print axioms gates
#check stages
#print axioms stages
#check remaining
#print axioms remaining
#print axioms heavy
#print axioms identity
#check initial
#print axioms initial
end ReturnFocus.Synthesis
