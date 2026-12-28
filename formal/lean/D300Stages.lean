import D300Controls

/- A single per-address correctness test for the first reader and ROMs.
   The initial reader need not emit an instruction for idle addresses.
   Hits are counted, so repeated true branches for the same non-idle
   name cannot pass because the resulting list must be a singleton. -/
namespace ReturnFocus.D300
open ClockCycle
open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open ReturnFocus.Hierarchy
open scoped Classical
variable {p k r a b w : Nat}

noncomputable def code (w : Nat) (sz : b = dim p k r) (t : Taps p k) (l : List Op) :=
  make w (fire sz t) .nop (.ring :: l)

theorem written (w : Nat) (sz : b = dim p k r) (t : Taps p k) (l : List Op) :
    Written (code w sz t l) := ⟨machine sz t (fun u : Op => u),rfl⟩

structure Branch (a : Nat) where
  op : Op
  onBit : Fin (2^(s a)) → Bool

def hits (i : Fin (2^(s a))) : List (Branch a) → List Op
  | [] => []
  | u::us => if u.onBit i then u.op :: hits i us else hits i us

def Covers (P : Word Op (s a) b) (l : List (Branch a)) :=
  ∀ i, (hits i l = if P.name i = .ring then [] else [P.name i]) ∨
    (P.name i = .nop ∧ hits i l = [])

def Reads (a : Nat) (sz : b = dim p k r) (t : Taps p k)
    (C : Nat) (valid : Dye → Prop) (l : List (Branch a)) :=
  ∀ u ∈ l, Ordinary u.op ∧ Test a u.onBit C sz t valid

theorem run_branches (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) {C : Nat} {valid : Dye → Prop}
    (l : List (Branch a)) (h : Reads a sz t C valid l) :
    ∃ w : List Op, w.length ≤ l.length * (2 * (C + gates a)) ∧ Plain w ∧
      ∀ β, valid β → ∀ (i : Fin (2^(s a))) (y : State b),
        Assembler.run (StepAct a sz t) β w (pack (i,y)) =
          pack (i,Assembler.run (fire sz t) β (hits i l) y) := by
  induction l with
  | nil => exact ⟨[],Nat.zero_le _,by simp [Plain],fun _ _ _ _ => rfl⟩
  | cons u us ih =>
    obtain ⟨ho,ht⟩ := h u List.mem_cons_self
    obtain ⟨q,hq,oq,eq⟩ := choose_gate sz t hf ha hp u.op ho ht
    obtain ⟨v,hv,ov,ev⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨q++v,?_,oq.append ov,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    · intro β hβ i y
      rw [Assembler.run_append,eq β hβ,ev β hβ,hits]
      cases e : u.onBit i <;> rfl

/-- Local assembly with arbitrary predicate tests and a common dye. -/
theorem assemble_stage (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) (old : List Op) (ho : Plain old)
    {C : Nat} {valid : Dye → Prop} (l : List (Branch a)) (h : Reads a sz t C valid l)
    (hc : Covers (code (s a) sz t old) l)
    (hlen : stageCost a (l.length * (2 * (C + gates a))) ≤ 2^w) :
    ∃ next : List Op, Plain next ∧ ∀ β, valid β →
      Implements (interp (code (s a) sz t old) β)
        (interp (code w (extend sz (s a)) (grow a t) next) β) := by
  obtain ⟨v,hv,ov,ev⟩ := run_branches sz t hf ha hp l h
  obtain ⟨u,hu,ou,eu⟩ := Phase.fixup a
  let inc := PrefixMachine.inc (s a)
  have oinc : Plain inc := PrefixMachine.inc_ordinary _
  have ofix : Plain u := ou
  let next := (u ++ v) ++ inc
  have len : (Op.ring :: next).length ≤ 2^w := by
    have hi : inc.length ≤ incCost a := PrefixMachine.inc_size _
    change u.length ≤ 2^37 * (s a)^7 at hu
    simp only [next,List.length_cons,List.length_append]
    unfold stageCost headCost at hlen
    omega
  refine ⟨next,(ofix.append ov).append oinc,?_⟩
  intro β hβ
  let P := code (s a) sz t old
  let act := StepAct a sz t
  have phase (i : Fin (2^(s a))) (y : State b) :
      Assembler.run act β (Op.ring :: u) (pack (i,y)) =
        pack (i,if P.name i = .ring then fire sz t β .ring y else y) := by
    have hz : P.name i = .ring ↔ i.val = 0 := (zero_only old ho i).2
    rw [show Assembler.run act β (Op.ring :: u) (pack (i,y)) =
        Assembler.run act β u (act β .ring (pack (i,y))) from rfl,
      eu (extend sz (s a)) (grow a t) hp]
    simp only [hz]
    exact selected_ring sz ha hp t hf β i y
  have rep (i : Fin (2^(s a))) (y : State b) :
      Assembler.run act β (Op.ring :: next) (pack (i,y)) =
        net (interp P β) (pack (i,y)) := by
    rw [show Op.ring :: next = ((Op.ring :: u) ++ v) ++ inc from rfl,
      Assembler.run_append,Assembler.run_append,phase,ev β hβ,
      PrefixMachine.inc_eq (s a) sz (grow a t),net,unpack_pack]
    change pack (tick (Nat.two_pow_pos (s a)) i,
      Assembler.run (fire sz t) β (hits i l) (if P.name i = .ring then fire sz t β .ring y else y)) =
      pack (tick (Nat.two_pow_pos (s a)) i, fire sz t β (P.name i) y)
    have covers : (hits i l = if P.name i = .ring then [] else [P.name i]) ∨
        (P.name i = .nop ∧ hits i l = []) := hc i
    rcases covers with he | ⟨hn,he⟩
    · rw [he]
      by_cases hname : P.name i = .ring
      · rw [ite_eq_left hname,ite_eq_left hname,hname]; rfl
      · rw [ite_eq_right hname,ite_eq_right hname]; rfl
    · rw [hn,he,nop,ite_eq_right (by simp : Op.nop ≠ Op.ring)]; rfl
  intro x
  refine (padding act β .nop (nop (extend sz (s a)) (grow a t) β) _ len x).trans ?_
  have he := rep (unpack (s:=s a) (b:=b) x).1 (unpack (s:=s a) (b:=b) x).2
  change Assembler.run act β (Op.ring :: next) (pack (unpack (s:=s a) (b:=b) x)) =
    net (interp P β) (pack (unpack (s:=s a) (b:=b) x)) at he
  rwa [pack_unpack] at he

noncomputable def lookup (P : Word Op (s a) b) (g : Op) : Branch a :=
  ⟨g,fun i => decide (P.name i = g)⟩

theorem lookup_hits (P : Word Op (s a) b) (l : List Op) (hl : l.Nodup)
    (i : Fin (2^(s a))) :
    hits i (l.map (lookup P)) = if P.name i ∈ l then [P.name i] else [] := by
  induction l with
  | nil => simp [hits]
  | cons g l ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,hits,ih h2]
    by_cases h : P.name i = g
    · simp [lookup,h,h1]
    · simp [lookup,h]

theorem rom_reads (sz : b = dim p k r) (t : Taps p k) (hp : s a+23+1 ≤ p)
    (P : Word Op (s a) b) :
    Reads a sz t (romQuery a) (HasWord dictionary P) (ord.map (lookup P)) := by
  intro u hu
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  refine ⟨in_ord.mp hg,?_⟩
  intro z
  obtain ⟨w,hw,ho,he⟩ := RomHW.query (s a) (positive _) g z
  refine ⟨w,hw,ho,?_⟩
  intro β hβ i y
  have hh := he p r k b sz (grow a t) P hp β hβ i y
  rw [toggle_eq] at hh
  simpa only [lookup,decide_eq_true_eq] using hh

theorem rom_step (sz : b = dim p k r) (t : Taps p k) (hf : Free a t)
    (ha : 0 < a) (hp : 2*a+5 ≤ p) (old : List Op) (ho : Plain old)
    (hr : s a+23+1 ≤ p) (hlen : tableCost a ≤ 2^w) :
    ∃ next : List Op, Plain next ∧ ∀ β, HasWord dictionary (code (s a) sz t old) β →
      Implements (interp (code (s a) sz t old) β)
        (interp (code w (extend sz (s a)) (grow a t) next) β) := by
  let P := code (s a) sz t old
  have hc : Covers P (ord.map (lookup P)) := by
    intro i
    left
    have hl : legal (P.name i) := (zero_only old ho i).1
    have hn : ord.Nodup := (List.nodup_cons.mp no_repeats).2
    rw [lookup_hits P ord hn]
    by_cases h : P.name i = .ring
    · have h' : P.name i ∉ ord := fun hm => (in_ord.mp hm).1 h
      rw [ite_eq_right h',ite_eq_left h]
    · rw [ite_eq_left (in_ord.mpr ⟨h,hl⟩),ite_eq_right h]
  have hs : (ord.map (lookup P)).length ≤ 842939 := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) dictionary_length
  have hs' := Nat.mul_le_mul_right (2*(romQuery a+gates a)) hs
  exact assemble_stage sz t hf ha hp old ho _ (rom_reads sz t hr P) hc
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hs' _) _) hlen)

#check assemble_stage
#check rom_step
#print axioms run_branches
#print axioms assemble_stage
#print axioms lookup_hits
#print axioms rom_reads
#print axioms rom_step
end ReturnFocus.D300