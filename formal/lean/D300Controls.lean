import D300Capacity
import Synthesis

/- Preserve the concrete polynomial lengths in the physical controlled-gate
   construction. The previously published Synthesis.gates returns a larger
   asymptotic budget. Uses the controlled bare operations as given. -/
namespace ReturnFocus.D300
open ClockCycle
open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch PortControl
open ReturnFocus.Hierarchy
open scoped Classical
variable {p k r a b : Nat}

def Plain (w : List Op) := ∀ g ∈ w, Ordinary g

theorem Plain.append {u v : List Op} (h : Plain u) (h' : Plain v) : Plain (u++v) :=
  fun g hg => (List.mem_append.mp hg).elim (h g) (h' g)

def Control (a : Nat) (sz : b = dim p k r) (t : Taps p k) (g : Op) :=
  ∃ (z : Port) (v : List Op), v.length ≤ gates a ∧ Plain v ∧
    (∀ β, Spare (CellBit sz z) (fire sz t β g)) ∧
    ∀ β (i : Fin (2^(s a))) y,
      Assembler.run (StepAct a sz t) β v (pack (i,y)) =
        pack (i,controlled (CellBit sz z) (fire sz t β g) y)

theorem heavy_control (sz : b = dim p k r) (t : Taps p k)
    (u : Heavy) (c : Option Port) (hu : Bare a sz t u) :
    Control a sz t (.heavy c u) := by
  obtain ⟨hs,hc,hv⟩ := hu
  cases c with
  | none =>
    obtain ⟨w,hw,ho,he⟩ := hv 0
    exact ⟨0,w,by unfold gates; omega,ho,fun β => hs β _,by intro β i y; rw [he,hc]⟩
  | some l =>
    obtain ⟨j,v,hjl,hjv,hlv⟩ := choose_two l
    obtain ⟨w,hw,ho,he⟩ := hv v
    have one : Plain [andOp j l v] := by
      unfold Plain; simpa using andOrd hjl hjv hlv
    have plain := one.append (v:=w) ho
    refine ⟨j,joint [andOp j l v] w,?_,plain.append plain,?_,?_⟩
    · have : 0 < (s a)^3 := Nat.pow_pos (positive a)
      simp only [joint,List.length_append,List.length_singleton,gates]
      omega
    · intro β
      rw [hc]
      exact spare_cond (bit_ne sz hjl) (hs β _) (hs β _)
    · intro β i y
      unfold StepAct at he ⊢
      rw [joint,Assembler.run_append,Assembler.run_append,Assembler.run_append,
        pack_and (s:=s a) sz (grow a t) β j l v i,he,
        pack_and (s:=s a) sz (grow a t) β j l v i,he,hc,hc]
      exact congrArg (fun x : State b => pack (i,x))
        (both _ _ _ _ (hs β j) (hs β l) (hs β v) (bit_ne sz hjv) (bit_ne sz hlv) y)

theorem control (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) (g : Op) (ho : Ordinary g) :
    Control a sz t g := by
  have hlight (u : Op) (hu : Light.Predicate u) (h : Ordinary u) :
      Control a sz t u := by
    obtain ⟨z,w,hw,hv,hsp,hc⟩ := Light.small_word sz t u hu h
    refine ⟨z,Light.physical (s a) w,?_,Light.physical_ordinary _ _ (fun q h' => (hv q h').1),hsp,?_⟩
    · have hs := positive a
      have h3 := Nat.pow_le_pow_right hs (by decide : 1 ≤ 3)
      rw [Nat.pow_one] at h3
      rw [Light.physical_size]
      unfold gates
      omega
    · intro β i y
      exact (Light.physical_eq sz (grow a t) β w hv i y).trans
        (congrArg (fun x => pack (i,x)) (hc β y))
  cases g with
  | nop =>
    refine ⟨0,[],Nat.zero_le _,by simp [Plain],?_,?_⟩
    · intro β
      rw [nop]
      exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    · intro β i y
      rw [nop]; unfold controlled; split <;> rfl
  | flip u => exact hlight _ trivial ho
  | cnot v u => exact hlight _ trivial ho
  | toffoli v w u => exact hlight _ trivial ho
  | swap v u => exact hlight _ trivial ho
  | portEdge h =>
    have hm : 96 ≤ 3^p := Nat.le_trans (by decide : 96 ≤ 3^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨j,v,jh,jv,hv⟩ := choose_two h
    have h6 : (PortGate.word j h v).length ≤ gates a := by
      have : 0 < (s a)^3 := Nat.pow_pos (positive a)
      rw [PortGate.word_length]; unfold gates; omega
    exact ⟨j,PortGate.word j h v,h6,PortGate.word_ordinary jh jv hv,
      fun β => PortGate.edge_spare sz t β hm jh,
      fun β => PortGate.word_eq sz t (grow a t) β hm jh jv hv⟩
  | heavy c u =>
    have h : 0 < p := by omega
    apply heavy_control
    cases u with
    | ringMirror side => exact FixedHeavy.bare_mirror sz t h side
    | tapeMirror side => exact MoveHeavy.bare_tape sz t side
    | digitMirror side => exact FixedHeavy.bare_digits sz t h side
    | digitSwap => exact FixedHeavy.bare_swap sz t h
    | rom => exact FixedHeavy.bare_rom sz t h
    | bulk => exact MoveHeavy.bare_bulk sz t hf ha hp
    | exchange second x y => exact FixedHeavy.bare_exchange sz t h second x y
  | ring => exact (ho.1 rfl).elim

/-- A truth test flips just z. It is evaluated for every y, including
    arbitrary initial values of any scratch ports. -/
def Test (a : Nat) (f : Fin (2^(s a)) → Bool) (C : Nat)
    (sz : b = dim p k r) (t : Taps p k) (valid : Dye → Prop) :=
  ∀ z : Port, ∃ q : List Op, q.length ≤ C ∧ Plain q ∧ ∀ β, valid β →
    ∀ (i : Fin (2^(s a))) (y : State b),
      Assembler.run (StepAct a sz t) β q (pack (i,y)) =
        pack (i,if f i then toggle (CellBit sz z) y else y)

theorem choose_gate (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) (g : Op) (ho : Ordinary g)
    {f : Fin (2^(s a)) → Bool} {C : Nat} {valid : Dye → Prop}
    (ht : Test a f C sz t valid) :
    ∃ w : List Op, w.length ≤ 2 * (C + gates a) ∧ Plain w ∧
      ∀ β, valid β → ∀ (i : Fin (2^(s a))) (y : State b),
        Assembler.run (StepAct a sz t) β w (pack (i,y)) =
          pack (i,if f i then fire sz t β g y else y) := by
  obtain ⟨z,v,hv,ov,hsp,hc⟩ := control sz t hf ha hp g ho
  obtain ⟨q,hq,oq,hx⟩ := ht z
  have h := oq.append ov
  refine ⟨joint q v,by simp only [joint,List.length_append]; omega,h.append h,?_⟩
  intro β hβ i y
  rw [joint,Assembler.run_append,Assembler.run_append,Assembler.run_append,
    hx β hβ,hc,hx β hβ,hc,dirty _ _ (hsp β) (f i = true) y]

#check control
#check choose_gate
#print axioms heavy_control
#print axioms control
#print axioms choose_gate
end ReturnFocus.D300