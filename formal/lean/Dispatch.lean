import SeedLower
import Phase
import PrefixMachine

/- The dispatcher uses a dirty port z. The first query toggles z by
   the predicate, the gate is controlled on the resulting bit, and
   both words are repeated. No correspondence between other colors
   is used; both words may use the same color table as the old gate. -/
namespace ReturnFocus.Dispatch
open ClockCycle
open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge
open scoped Classical
variable {a b s p k r K E D : Nat}

abbrev CellBit (sz : b = dim p k r) (z : Port) := wire sz (.y z)
def toggle (j : Fin b) (x : State b) : State b := fun u =>
  if u = j then !(x u) else x u

theorem toggle2 (j : Fin b) (x : State b) : toggle j (toggle j x) = x := by
  funext u
  by_cases h : u = j <;> simp [toggle,h]

theorem toggle_at (j : Fin b) (x : State b) : toggle j x j = !(x j) := by
  simp [toggle]

theorem inject_wire (sz : b = dim p k r) : Function.Injective (wire sz) := by
  intro i j h
  have he := congrArg (fun u => decode p k r (u.cast sz)) h
  simpa [wire,decode_encode] using he

theorem toggle_eq (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (z : Port) (x : State b) :
    fire sz t β (.flip (.y z)) x = toggle (CellBit sz z) x := by
  rw [← put_view sz x]
  apply ext_wire sz
  intro i
  rw [fire_wire]
  by_cases h : i = .y z
  · subst i
    rw [toggle_at,put_wire]
    simp [physicalRow,gate,terminal,Row.run,source]
  · have h' := (inject_wire sz).ne h
    rw [toggle,ite_eq_right h',put_wire]
    simp [physicalRow,gate,terminal,Row.run,source,Ne.symm h,idle]

/-- Commutation with the borrowed bit, no write to it, and order two. -/
def Spare (j : Fin b) (H : State b → State b) : Prop :=
  (∀ y, H (H y) = y) ∧ (∀ y, H y j = y j) ∧
  (∀ y, toggle j (H y) = H (toggle j y))

def controlled (j : Fin b) (H : State b → State b) (y : State b) :=
  if y j then H y else y

theorem dirty (j : Fin b) (H : State b → State b) (h : Spare j H)
    (f : Prop) [Decidable f] (y : State b) :
    let Q := fun v => if f then toggle j v else v
    controlled j H (Q (controlled j H (Q y))) = if f then H y else y := by
  by_cases hf : f
  · cases hbit : y j <;> simp [hf,controlled,toggle_at,hbit,h.2.2,h.2.1,toggle2]
  · cases hbit : y j <;> simp [hf,controlled,hbit,h.2.1,h.1]

noncomputable abbrev StepAct (a : Nat) (sz : b = dim p k r) (t : Taps p k) :=
  fire (extend sz (Hierarchy.s a)) (grow a t)

def Small (E a : Nat) (v : List Op) := v.length ≤ Hierarchy.budget E a ∧
    ∀ g ∈ v, Ordinary g

def Query (K E : Nat) :=
  ∀ p r a k b (sz : b = dim p k r) (t : Taps p k) (P : Word Op (Hierarchy.s a) b),
    Ready K p k a t P.name → 0 < a → 2*a+5 ≤ p →
    ∀ (g : Op) (z : Port), ∃ q : List Op, Small E a q ∧
      ∀ β, test K P β → ∀ i y,
        Assembler.run (StepAct a sz t) β q (pack (i,y)) =
          pack (i,if P.name i = g then toggle (CellBit sz z) y else y)

/-- This has no clock lookup or address predicate. It controls one old
    physical gate with a free port. The old k/r split may be arbitrary. -/
def Gates (E : Nat) :=
  ∀ p r a k b (sz : b = dim p k r) (t : Taps p k), Free a t → 0 < a → 2*a+5 ≤ p →
    ∀ g, Ordinary g → ∃ (z : Port) (v : List Op), Small E a v ∧
      (∀ β, Spare (CellBit sz z) (fire sz t β g)) ∧
      ∀ β (i : Fin (2^(Hierarchy.s a))) y,
        Assembler.run (StepAct a sz t) β v (pack (i,y)) =
          pack (i,controlled (CellBit sz z) (fire sz t β g) y)

def joint (q v : List Op) := (q ++ v) ++ (q ++ v)

theorem joint_small {q v : List Op} (hq : Small E a q) (hv : Small E a v) :
    (joint q v).length ≤ 4 * Hierarchy.budget E a ∧ ∀ g ∈ joint q v, Ordinary g := by
  constructor
  · have h1 := hq.1
    have h2 := hv.1
    simp only [joint,List.length_append]
    omega
  · intro g hg
    have good (h : g ∈ q ++ v) := (List.mem_append.mp h).elim (hq.2 g) (hv.2 g)
    exact (List.mem_append.mp hg).elim good good

theorem select_one (hq : Query K E) (hg : Gates E)
    (sz : b = dim p k r) (t : Taps p k) (P : Word Op (Hierarchy.s a) b)
    (he : P.act = fire sz t) (hr : Ready K p k a t P.name)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) (g : Op) (ho : Ordinary g) :
    ∃ w : List Op, w.length ≤ 4 * Hierarchy.budget E a ∧ (∀ u ∈ w, Ordinary u) ∧
      ∀ β, test K P β → ∀ i y,
        Assembler.run (StepAct a sz t) β w (pack (i,y)) =
          pack (i,if P.name i = g then P.act β g y else y) := by
  obtain ⟨z,v,hv,hsp,hc⟩ := hg p r a k b sz t (hr.1 _ (Nat.le_refl _)) ha hp g ho
  obtain ⟨q,hq,hx⟩ := hq p r a k b sz t P hr ha hp g z
  exact ⟨joint q v,(joint_small hq hv).1,(joint_small hq hv).2,by
    intro β ht i y
    rw [joint,Assembler.run_append,Assembler.run_append,Assembler.run_append,
      hx β ht,hc,hx β ht,hc,he,dirty _ _ (hsp β) (P.name i = g) y]⟩

theorem dispatch (hq : Query K E) (hg : Gates E)
    (sz : b = dim p k r) (t : Taps p k) (P : Word Op (Hierarchy.s a) b)
    (he : P.act = fire sz t) (hr : Ready K p k a t P.name)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) :
    ∃ w : Op → List Op, (∀ g, (w g).length ≤ 4 * Hierarchy.budget E a) ∧
      (∀ g ∈ ord, ∀ u ∈ w g, Ordinary u) ∧
      ∀ β, test K P β → ∀ g ∈ ord, Selected P (StepAct a sz t) w β g := by
  let f := select_one hq hg sz t P he hr ha hp
  let w : Op → List Op := fun g => if h : Ordinary g then Classical.choose (f g h) else []
  refine ⟨w,?_,?_,?_⟩
  · intro g
    dsimp only [w]
    split
    next h => exact (Classical.choose_spec (f g h)).1
    · exact Nat.zero_le _
  · intro g h
    dsimp only [w]
    rw [dite_eq_left (in_ord.mp h)]
    exact (Classical.choose_spec (f g (in_ord.mp h))).2.1
  · intro β ht g h i y
    dsimp only [w]
    rw [dite_eq_left (in_ord.mp h)]
    exact (Classical.choose_spec (f g (in_ord.mp h))).2.2 β ht i y

theorem pow_cost {c d : Nat} (h : c + d ≤ E) (a : Nat) :
    2^c * (Hierarchy.s a)^d ≤ Hierarchy.budget E a := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Hierarchy.clock_bits a) d))
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  let t := 2*a+1
  have ht : 1 ≤ t := by omega
  have h2 : t ≤ t^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ ht
  have h3 := Nat.mul_le_mul_right (t^2) h
  rw [Nat.add_mul] at h3
  have hc : c ≤ c*t^2 := Nat.le_mul_of_pos_right _ (by omega)
  have hd : t*d ≤ d*t^2 := by rw [Nat.mul_comm t d]; exact Nat.mul_le_mul_left _ h2
  change c+t*d ≤ E*t^2
  omega

theorem scale {c : Nat} (h : c + E ≤ D) (a : Nat) :
    2^c * Hierarchy.budget E a ≤ Hierarchy.budget D a := by
  unfold Hierarchy.budget
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h' := Nat.mul_le_mul_right ((2*a+1)^2) h
  rw [Nat.add_mul] at h'
  have hh : c ≤ c*(2*a+1)^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  omega

theorem bounded (hD : 22 + E ≤ D) (a : Nat) : Bound D a (4*Hierarchy.budget E a) := by
  apply Nat.le_trans _ (scale hD a)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem blocks (hE : 44 ≤ E) (hD : 22 + E ≤ D) (hq : Query K E) (hg : Gates E) :
    Blocks K D := by
  intro p r a k b sz t P he hr _ _ hlarge hp _
  have ha : 0 < a := by unfold Hierarchy.threshold at hlarge; omega
  obtain ⟨d,hd,ho,hs⟩ := dispatch hq hg sz t P he hr ha hp
  obtain ⟨u,hu,huo,hue⟩ := Phase.fixup a
  refine ⟨4*Hierarchy.budget E a,u,PrefixMachine.inc (Hierarchy.s a),d,
    bounded hD a,?_,?_,hd,huo,PrefixMachine.inc_ordinary _,ho,
    hue (extend sz (Hierarchy.s a)) (grow a t) hp, PrefixMachine.inc_eq (Hierarchy.s a) sz (grow a t), hs⟩
  · have h : u.length ≤ Hierarchy.budget E a :=
      Nat.le_trans hu (pow_cost (c:=37) (d:=7) hE a)
    have hpos : 0 < Hierarchy.budget E a := Nat.two_pow_pos _
    omega
  · have h : (PrefixMachine.inc (Hierarchy.s a)).length ≤ Hierarchy.budget E a :=
      Nat.le_trans (PrefixMachine.inc_size _) (pow_cost (c:=7) (d:=4) (by omega) a)
    omega

theorem remaining (K U C E D : Nat) (hC : 16 ≤ C) (hu : 11+U ≤ C)
    (hE : 44 ≤ E) (hD : 22+E ≤ D)
    (seed : SeedLower.Accessible K U C D) (hq : Query K E) (hg : Gates E) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  SeedLower.remaining _ _ _ _ hC hu seed (blocks hE hD hq hg)

#print axioms toggle_eq
#print axioms dirty
#print axioms select_one
#print axioms dispatch
#print axioms pow_cost
#print axioms bounded
#print axioms blocks
#check remaining
#print axioms remaining
end ReturnFocus.Dispatch
