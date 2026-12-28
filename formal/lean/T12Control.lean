import D300Stages

/- The extension is only used for the last clock layer. The first stage
   still reads old opcodes, and the enlarged alphabet embeds their actions. -/
namespace ReturnFocus.T12Control
open ClockCycle Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open Hierarchy (s)
open D300 (gates Plain Branch hits Covers code stageCost headCost incCost)
open scoped Classical

variable {Γ : Type} {p k r a b w C : Nat}

/-- A single test per borrowed port, good for all dyes, addresses and data. -/
def Test (a : Nat) (sz : b = dim p k r) (act : Act (Op ⊕ Γ) (s a+b))
    (C : Nat) (f : Fin (2^(s a)) → Bool) :=
  ∀ z : Port, ∃ q : List (Op ⊕ Γ), q.length ≤ C ∧
    ∀ β (i : Fin (2^(s a))) (y : State b),
      Assembler.run act β q (pack (i,y)) =
        pack (i,if f i then toggle (CellBit sz z) y else y)

def Reads (a : Nat) (sz : b = dim p k r) (act : Act (Op ⊕ Γ) (s a+b))
    (C : Nat) (l : List (Branch a)) :=
  ∀ u ∈ l, Ordinary u.op ∧ Test a sz act C u.onBit

theorem run_inl (sz : b = dim p k r) (t : Taps p k)
    (act : Act (Op ⊕ Γ) (s a+b)) (hold : ∀ β g, act β (.inl g) = StepAct a sz t β g)
    (β : Dye) (v : List Op) (x : State (s a+b)) :
    Assembler.run act β (v.map Sum.inl) x = Assembler.run (StepAct a sz t) β v x := by
  have eq : act β ∘ Sum.inl = StepAct a sz t β := funext (hold β)
  rw [Assembler.run, List.map_map, eq]
  rfl

/-- Run the same test and the same controlled gate twice. The first
    execution may change the borrowed port. The second restores it. -/
theorem choose_gate (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p)
    (act : Act (Op ⊕ Γ) (s a+b)) (hold : ∀ β g, act β (.inl g) = StepAct a sz t β g)
    (g : Op) (ho : Ordinary g) {f : Fin (2^(s a)) → Bool} (ht : Test a sz act C f) :
    ∃ w : List (Op ⊕ Γ), w.length ≤ 2 * (C + gates a) ∧
      ∀ β (i : Fin (2^(s a))) (y : State b),
        Assembler.run act β w (pack (i,y)) =
          pack (i,if f i then fire sz t β g y else y) := by
  obtain ⟨z,v,hv,_,hsp,hc⟩ := D300.control sz t hf ha hp g ho
  obtain ⟨q,hq,hx⟩ := ht z
  let step : List (Op ⊕ Γ) := q ++ v.map Sum.inl
  refine ⟨step ++ step,?_,?_⟩
  · simp only [step,List.length_append,List.length_map]
    omega
  intro β i y
  rw [Assembler.run_append,show step = q ++ v.map Sum.inl from rfl,
    Assembler.run_append,Assembler.run_append,run_inl sz t act hold,run_inl sz t act hold,
    hx,hc,hx,hc,dirty _ _ (hsp β) (f i = true) y]

/-- Preserve the full ordered list of hits. No uniqueness or disjointness
    of the tests is needed here. -/
theorem run_branches (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p)
    (act : Act (Op ⊕ Γ) (s a+b)) (hold : ∀ β g, act β (.inl g) = StepAct a sz t β g)
    (l : List (Branch a)) (h : Reads a sz act C l) :
    ∃ v : List (Op ⊕ Γ), v.length ≤ l.length * (2 * (C + gates a)) ∧
      ∀ β (i : Fin (2^(s a))) (y : State b),
        Assembler.run act β v (pack (i,y)) =
          pack (i,Assembler.run (fire sz t) β (hits i l) y) := by
  induction l with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ _ => rfl⟩
  | cons u us ih =>
    obtain ⟨ho,ht⟩ := h u List.mem_cons_self
    obtain ⟨q,hq,eq⟩ := choose_gate sz t hf ha hp act hold u.op ho ht
    obtain ⟨v,hv,ev⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨q ++ v,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm q.length]
      exact Nat.add_le_add hv hq
    intro β i y
    rw [Assembler.run_append,eq,ev,hits]
    cases u.onBit i <;> rfl

/-- The exceptional word is the old ring followed by Phase.fixup, as
    certified by Phase.select_ring. Append the exact tests and prefix
    increment before padding the resulting list with embedded idle letters. -/
theorem assemble_stage (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p)
    (act : Act (Op ⊕ Γ) (s a+b)) (hold : ∀ β g, act β (.inl g) = StepAct a sz t β g)
    (old : List Op) (ho : Plain old) (l : List (Branch a)) (h : Reads a sz act C l)
    (hc : Covers (code (s a) sz t old) l)
    (hlen : stageCost a (l.length * (2 * (C + gates a))) ≤ 2^w) :
    ∃ next : List (Op ⊕ Γ), next.length ≤ 2^w ∧ ∀ β,
      Implements (interp (code (s a) sz t old) β) (interp (make w act (.inl .nop) next) β) := by
  obtain ⟨v,hv,ev⟩ := run_branches sz t hf ha hp act hold l h
  obtain ⟨u,hu,_,eu⟩ := Phase.select_ring a ha
  let inc := PrefixMachine.inc (s a)
  let next : List (Op ⊕ Γ) := ((Op.ring :: u).map Sum.inl ++ v) ++ inc.map Sum.inl
  have len : next.length ≤ 2^w := by
    have hi : inc.length ≤ incCost a := PrefixMachine.inc_size _
    change 1 + u.length ≤ headCost a at hu
    simp only [next,List.length_append,List.length_map,List.length_cons]
    rw [Nat.add_comm u.length 1]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hu hv) hi) hlen
  refine ⟨next,len,?_⟩
  intro β
  let P := code (s a) sz t old
  have phase (i : Fin (2^(s a))) (y : State b) :
      Assembler.run act β ((Op.ring :: u).map Sum.inl) (pack (i,y)) =
        pack (i,if P.name i = .ring then fire sz t β .ring y else y) := by
    have hz : P.name i = .ring ↔ i.val = 0 := (zero_only old ho i).2
    rw [run_inl sz t act hold]
    simp only [hz]
    exact eu sz t hp hf β i y
  have rep (i : Fin (2^(s a))) (y : State b) :
      Assembler.run act β next (pack (i,y)) = net (interp P β) (pack (i,y)) := by
    unfold next
    rw [Assembler.run_append,Assembler.run_append,phase,ev,
      run_inl sz t act hold,net,unpack_pack]
    have ticked := PrefixMachine.inc_eq (s a) sz (grow a t) β i
    change ∀ z, Assembler.run (StepAct a sz t) β inc (pack (i,z)) =
      pack (tick (Nat.two_pow_pos (s a)) i,z) at ticked
    rw [ticked]
    change pack (tick (Nat.two_pow_pos (s a)) i,
      Assembler.run (fire sz t) β (hits i l) (if P.name i = .ring then fire sz t β .ring y else y)) =
      pack (tick (Nat.two_pow_pos (s a)) i,fire sz t β (P.name i) y)
    have covers : (hits i l = if P.name i = .ring then [] else [P.name i]) ∨
        (P.name i = .nop ∧ hits i l = []) := hc i
    rcases covers with he | ⟨hn,he⟩
    · rw [he]
      by_cases hname : P.name i = .ring
      · rw [ite_eq_left hname,ite_eq_left hname,hname]
        rfl
      · rw [ite_eq_right hname,ite_eq_right hname]
        rfl
    · rw [hn,he,nop,ite_eq_right (by simp : Op.nop ≠ Op.ring)]
      rfl
  have idle : act β (.inl .nop) = id :=
    (hold β .nop).trans (nop (extend sz (s a)) (grow a t) β)
  intro x
  refine (padding act β _ idle _ len x).trans ?_
  have he := rep (unpack (s:=s a) (b:=b) x).1 (unpack (s:=s a) (b:=b) x).2
  change Assembler.run act β next (pack (unpack (s:=s a) (b:=b) x)) =
    net (interp P β) (pack (unpack (s:=s a) (b:=b) x)) at he
  rwa [pack_unpack] at he

#check Test
#check Reads
#check run_inl
#check D300.control
#check dirty
#check choose_gate
#check run_branches
#check Phase.select_ring
#check PrefixMachine.inc_eq
#check assemble_stage
#print axioms Test
#print axioms Reads
#print axioms run_inl
#print axioms D300.control
#print axioms dirty
#print axioms choose_gate
#print axioms run_branches
#print axioms Phase.select_ring
#print axioms PrefixMachine.inc_eq
#print axioms assemble_stage
end ReturnFocus.T12Control
