import Invariant
import BeforeAfter
import SeedRing

/- Physical seed assembly.  Hypotheses about one guarded two-cell gate
   are distinguished from the random-access property of the generator.
   In particular we do NOT posit that an arbitrary short word has a
   small-width address decoder. -/
namespace ReturnFocus.SeedLower
open ClockCycle
open ReturnFocus Invariant Assembler Bridge Locality OpCodes PhysicalRing Reduction
open scoped Classical

abbrev Job (p : Nat) := BeforeAfter.Mode (3^p-1) × BeforeAfter.Shear (3^p-1)
abbrev Task (p r : Nat) := Carry.Leaf (64+r) (3^p-1)
abbrev Node (p r : Nat) := Macro (64+r) (3^p-1)
abbrev Hooks (p : Nat) : Taps p 0 := fun _ => none
noncomputable abbrev hardware (p r : Nat) := fire (Route.sz p r) (Hooks p)
variable {p r K E C D a : Nat}

def emit (u : Job p → List Op) (v : Task p r → List Op) : Node p r → List Op
  | .ring => [.ring]
  | .after => (BeforeAfter.afterCode _).flatMap u
  | .leaf l => v l
  | .before => (BeforeAfter.beforeCode _).flatMap u

def Terms (E p r : Nat) (v : Task p r → List Op) : Prop :=
  ∀ l, (v l).length ≤ 2^(E*p) ∧ (∀ g ∈ v l, Ordinary g) ∧
    ∀ β x, Assembler.run (hardware p r) β (v l) (Route.π p r x) =
      Route.π p r (l.act x)

def Shears (E : Nat) (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (u : Job p → List Op) : Prop :=
  ∀ j, (u j).length ≤ 2^(E*p) ∧ (∀ g ∈ u j, Ordinary g) ∧
    ∀ β x, Assembler.run (hardware p r) β (u j) (Route.π p r x) =
      Route.π p r (BeforeAfter.emit (Carry.baseAssign p r hr hc) j x)

theorem ternary_bound (p : Nat) : 3^p ≤ 2^(2*p) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem terms_exist (hr : r < 10*3^p) (hp : 20 ≤ p) (hE : 3 ≤ E) :
    ∃ v, Terms E p r v := by
  let v := fun l => Classical.choose (Route.leaf_ordinary p r l)
  refine ⟨v,fun l => ?_⟩
  obtain ⟨h1,h2,h3⟩ := Classical.choose_spec (Route.leaf_ordinary p r l)
  refine ⟨Nat.le_trans h1 ?_,h2,h3 (Hooks p)⟩
  have hp' : 0 < 3^p := Nat.pow_pos (by decide)
  have h := Nat.mul_le_mul_right p hE
  calc
    _ ≤ 2^20 * 3^p := by omega
    _ ≤ 2^20 * 2^(2*p) := Nat.mul_le_mul_left _ (ternary_bound _)
    _ ≤ 2^(E*p) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem shear_word {hr : r < 10*3^p} {hc : 10*3^p < 16*(2*3^p/3-64)}
    {u : Job p → List Op} (hu : Shears E hr hc u)
    (w : List (Job p)) (β : Dye) (x : State (W p r)) :
    Assembler.run (hardware p r) β (w.flatMap u) (Route.π p r x) =
      Route.π p r (BeforeAfter.physical (Carry.baseAssign p r hr hc) w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    rw [List.flatMap_cons,Assembler.run_append,(hu j).2.2]
    exact ih _

theorem macro_eval {hr : r < 10*3^p} {hc : 10*3^p < 16*(2*3^p/3-64)}
    {u : Job p → List Op} {v : Task p r → List Op}
    (hu : Shears E hr hc u) (hv : Terms E p r v)
    (β : Dye) (g : Node p r) (x : State (W p r)) :
    Assembler.run (hardware p r) β (emit u v g) (Route.π p r x) =
      Route.π p r (g.eval (Carry.baseAssign p r hr hc) x) := by
  obtain ⟨h1,h2⟩ := BeforeAfter.power_wires p (Carry.baseAssign p r hr hc)
  cases g with
  | ring => exact SeedRing.seed_piece hr hc _ _ _
  | leaf l => exact (hv l).2.2 _ _
  | after => rw [emit,shear_word hu,h2]; rfl
  | before => rw [emit,shear_word hu,h1]; rfl

theorem size_macro {hr : r < 10*3^p} {hc : 10*3^p < 16*(2*3^p/3-64)}
    {u : Job p → List Op} {v : Task p r → List Op}
    (hu : Shears E hr hc u) (hv : Terms E p r v)
    (g : Node p r) : (emit u v g).length ≤ 2^((4+E)*p) := by
  have hm : 3^p * 3^p ≤ 2^(4*p) := by
    have h := Nat.mul_le_mul (ternary_bound p) (ternary_bound p)
    rwa [← Nat.pow_add 2,show 2*p+2*p=4*p by omega] at h
  have hp' : 0 < 3^p := Nat.pow_pos (by decide)
  have hb : (BeforeAfter.beforeCode (3^p-1)).length ≤ 2^(4*p) := by
    rw [(BeforeAfter.lengths _).1]
    have ht := Nat.mul_le_mul_right (3^p) hp'
    omega
  have ha : (BeforeAfter.afterCode (3^p-1)).length ≤ 2^(4*p) := by
    rw [(BeforeAfter.lengths _).2, Nat.sub_add_cancel hp',Nat.mul_sub,Nat.mul_one]
    have hle := Nat.mul_le_mul_right (3^p) hp'
    rw [Nat.one_mul] at hle
    apply Nat.le_trans _ hm
    have hbase := Nat.sub_add_cancel hle
    rw [Nat.add_comm] at hbase
    exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le (3^p) 1) _) (Nat.le_of_eq hbase)
  cases g with
  | ring => exact Nat.two_pow_pos _
  | leaf l => exact Nat.le_trans (hv l).1 (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right p (Nat.le_add_left _ _)))
  | before =>
    rw [emit,Nat.add_mul,Nat.pow_add]
    exact Nat.le_trans (Wiring.flat_length _ u _ (fun j => (hu j).1))
      (Nat.mul_le_mul_right _ hb)
  | after =>
    rw [emit,Nat.add_mul,Nat.pow_add]
    exact Nat.le_trans (Wiring.flat_length _ u _ (fun j => (hu j).1))
      (Nat.mul_le_mul_right _ ha)

theorem size_seed {hr : r < 10*3^p} {hc : 10*3^p < 16*(2*3^p/3-64)}
    {u : Job p → List Op} {v : Task p r → List Op} {w : List (Task p r)}
    (hu : Shears E hr hc u) (hv : Terms E p r v) (hw : GoodCarry p r w)
    (hp : 14 ≤ p) (hC : 11+E ≤ C) (hs : C*p ≤ Hierarchy.s a) :
    ((base w).flatMap (emit u v)).length ≤ 2^(Hierarchy.s a) := by
  have h : (base w).length ≤ 2^(14+6*p) := by
    have hx := Carry.carry_budget_bound p r hr hc
    have ht := hw.1
    simp only [base,List.length_cons,List.length_append,List.length_map,List.length_nil]
    omega
  have hh := Nat.mul_le_mul_right p hC
  rw [Nat.add_mul] at hh
  apply Nat.le_trans (Wiring.flat_length _ _ _ (size_macro hu hv))
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [← Nat.pow_add,Nat.add_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tail_plain {hr : r < 10*3^p} {hc : 10*3^p < 16*(2*3^p/3-64)}
    {u : Job p → List Op} {v : Task p r → List Op}
    (hu : Shears E hr hc u) (hv : Terms E p r v) (w : List (Task p r)) :
    ∃ t : List Op, (base w).flatMap (emit u v) = .ring :: t ∧ ∀ g ∈ t, Ordinary g := by
  have flat (l : List (Job p)) (g) (hg : g ∈ l.flatMap u) : Ordinary g := by
    obtain ⟨j,_,he⟩ := List.mem_flatMap.mp hg
    exact (hu j).2.1 _ he
  refine ⟨((Macro.after :: (w.map Macro.leaf ++ [Macro.before])).flatMap (emit u v)),rfl,?_⟩
  intro g hg
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hg
  rcases List.mem_cons.mp hj with h|h
  · subst j; exact flat _ _ he
  rcases List.mem_append.mp h with h|h
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    exact (hv l).2.1 _ he
  · rw [List.mem_singleton] at h
    subst j; exact flat _ _ he

def Accessible (K E C D : Nat) :=
  ∀ p r a, Hierarchy.lower C D 23 ≤ p → C*p ≤ Hierarchy.s a →
    2*Hierarchy.threshold D < a →
    ∀ (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)),
    ∃ (w : List (Task p r)) (u : Job p → List Op) (v : Task p r → List Op),
      GoodCarry p r w ∧ Shears E hr hc u ∧ Terms E p r v ∧
      Simple K a (make (Hierarchy.s a) (hardware p r) .nop
        ((base w).flatMap (emit u v))).name

theorem pieces (hC : 11+E ≤ C) (h : Accessible K E C D) :
    SeedPieces (layout K) C D := by
  intro p r a hp hs ha hr hc
  obtain ⟨w,u,v,hw,hu,hv,hsimple⟩ := h p r a hp hs ha hr hc
  have hp' : 14 ≤ p := by unfold Hierarchy.lower at hp; omega
  refine ⟨w,hardware p r,emit u v,Route.π p r,Route.ρ p r,
    hw,Route.ρπ p r,Route.πρ p r,nop _ _, size_seed hu hv hw hp' hC hs,?_,
    fun β g _ => macro_eval hu hv β g⟩
  refine ⟨⟨0,Route.sz p r,Hooks p,rfl⟩,?_,?_,0,Route.sz p r,Hooks p,rfl,
    ready_initial hsimple⟩
  · obtain ⟨t,ht,ht'⟩ := tail_plain hu hv w
    rw [ht]; exact fun i => (zero_only _ ht' i).1
  · obtain ⟨t,ht,ht'⟩ := tail_plain hu hv w
    rw [ht]; exact fun i => (zero_only _ ht' i).2

theorem remaining (K E C D : Nat) (hC : 16 ≤ C) (he : 11+E ≤ C)
    (seed : Accessible K E C D) (blocks : Invariant.Blocks K D) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  Invariant.remaining _ _ _ hC (pieces he seed) blocks

#print axioms terms_exist
#print axioms shear_word
#print axioms macro_eval
#print axioms size_macro
#print axioms size_seed
#print axioms tail_plain
#print axioms pieces
#check remaining
#print axioms remaining
end ReturnFocus.SeedLower
