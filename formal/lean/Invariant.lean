import Reduction
import Formula
import PhysicalRing

/- A specific syntactic invariant and the legal source alphabet.
   No orbit or correct-simulation assertion is built into this invariant. -/
namespace ReturnFocus.Invariant
open ClockCycle
open ReturnFocus Bridge Assembler Locality OpCodes PhysicalRing
open scoped Classical
variable {p k r a b K C D : Nat}

def Simple (K a : Nat) (name : Fin (2^(Hierarchy.s a)) → Op) : Prop :=
  ∀ op : Op, ∃ b d : Nat, b ≤ K*(2*a+1) ∧ d ≤ K*(2*a+1) ∧
    ∃ (prog : Formula.Bits b → Formula.Branch (Hierarchy.s a) b)
      (start accept : Formula.Bits b),
      ∀ i, Formula.iter (Formula.move prog (binary i)) (2^d) start = accept ↔ name i = op

/-- Every old opcode can be tested from one tape terminal, independently
    of suffix length, using four arbitrary bit values. -/
theorem simple_lookup {name : Fin (2^(Hierarchy.s a)) → Op}
    (hs : Simple K a name) (op : Op) :
    ∃ W : List Formula.Op, W.length ≤ Hierarchy.budget (14+2*K*(K+1)) a ∧
      ∀ (t : Nat) (hn : Hierarchy.s a ≤ t+1) (x : ClockROM.Tape t) (z i j d : Bool),
        ∃ q : Bool, Formula.operate W (x,(z,i,j),d) = (x,(z ^^ q,i,j),d) ∧
          (q = true ↔ name (num (ClockROM.front hn x)) = op) := by
  obtain ⟨b,u,hb,hu,f,y,v,h⟩ := hs op
  obtain ⟨W,hw,hW⟩ := Formula.initial_decoder f hu hb y v
  refine ⟨W,hw,?_⟩
  intro t hn x z i j d
  obtain ⟨q,hq,he⟩ := hW t hn x z i j d
  have h' := h (num (ClockROM.front hn x))
  rw [binary_num] at h'
  exact ⟨q,hq,he.trans h'⟩

def Ready (K p k a : Nat) (t : Taps p k) (name : Fin (2^(Hierarchy.s a)) → Op) :=
  (∀ d, d ≤ a → Free d t) ∧
  ((k = 0 ∧ Simple K a name) ∨ Hierarchy.s a + 23 + 1 ≤ p)

def layout (K : Nat) : Family Op := fun p r a {b} P =>
  ∃ k, ∃ (sz : b = dim p k r) (t : Taps p k),
    P.act = fire sz t ∧ Ready K p k a t P.name

theorem ready_initial {name : Fin (2^(Hierarchy.s a)) → Op} (hs : Simple K a name) :
    Ready K p 0 a (fun _ => none) name :=
  ⟨fun d _ => free_initial d p, .inl ⟨rfl,hs⟩⟩

theorem ready_step {t : Taps p k} {name : Fin (2^(Hierarchy.s a)) → Op}
    (h : Ready K p k a t name) (ha : 0 < a) (hp : Hierarchy.s (a/2)+23+1 ≤ p)
    (next : Fin (2^(Hierarchy.s (a/2))) → Op) :
    Ready K p (Hierarchy.s a+k) (a/2) (grow a t) next := by
  refine ⟨?_,.inr hp⟩
  intro d hd
  exact (h.1 d (by omega)).kept (by omega)

def Ordinary (g : Op) := g ≠ .ring ∧ legal g
noncomputable def ord := dictionary.letters.filter (fun g => decide (Ordinary g))
noncomputable def order := Op.ring :: ord

theorem in_ord {g : Op} : g ∈ ord ↔ Ordinary g := by
  rw [ord,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨dictionary.cover _,h⟩⟩

theorem no_repeats : order.Nodup := by
  rw [order,List.nodup_cons]
  exact ⟨fun h => (in_ord.mp h).1 rfl,dictionary_nodup.filter _⟩

theorem in_order {g : Op} (h : legal g) : g ∈ order := by
  rw [order,List.mem_cons,in_ord]
  by_cases hh : g = .ring
  · exact .inl hh
  · exact .inr ⟨hh,h⟩

theorem order_bound : order.length ≤ 842940 := by
  have h : ord.length ≤ dictionary.letters.length := List.length_filter_le _ _
  rw [order,List.length_cons]
  exact Nat.succ_le_succ (Nat.le_trans h dictionary_length)

theorem emit_plain (pieces : Op → List Op) (inc : List Op)
    (ho : ∀ g ∈ ord, ∀ a ∈ pieces g, Ordinary a) (hi : ∀ a ∈ inc, Ordinary a) :
    ∀ a ∈ ord.flatMap pieces ++ inc, Ordinary a := by
  intro a h
  rcases List.mem_append.mp h with he|he
  · obtain ⟨g,hg,ha⟩ := List.mem_flatMap.mp he
    exact ho g hg a ha
  exact hi _ he

theorem zero_only (tail : List Op) (h : ∀ g ∈ tail, Ordinary g)
    (i : Fin (2^b)) :
    let g := (Op.ring :: tail)[i.val]?.getD .nop
    legal g ∧ (g = .ring ↔ i.val = 0) := by
  dsimp only
  cases hx : i.val with
  | zero => simp [legal]
  | succ j =>
    rw [List.getElem?_cons_succ]
    cases hj : tail[j]? with
    | none => simp [legal]
    | some u =>
      have hu := h u (List.mem_of_getElem? hj)
      exact ⟨hu.2,by simp [hu.1]⟩

/-- A concrete stage preserves the invariant if the body is ordinary
    except for its first ring symbol. It does not need an address
    complexity condition on the next stage. -/
theorem track_step (sz : b = dim p k r) (t : Taps p k)
    (name : Fin (2^(Hierarchy.s a)) → Op)
    (h : Ready K p k a t name) (ha : 0 < a) (hp : Hierarchy.s (a/2)+23+1 ≤ p)
    (tail : List Op) (ht : ∀ g ∈ tail, Ordinary g) :
    let sz' := extend sz (Hierarchy.s a)
    let t' := grow a t
    Reduction.tracked (layout K) p r (a/2)
      (make (Hierarchy.s (a/2)) (fire sz' t') .nop (.ring :: tail)) := by
  dsimp only
  exact ⟨⟨_,extend sz (Hierarchy.s a),grow a t,rfl⟩,
    (fun i => (zero_only tail ht i).1),(fun i => (zero_only tail ht i).2),
    _,extend sz (Hierarchy.s a),grow a t,rfl,ready_step h ha hp _⟩


def Bound (D a L : Nat) := 842941 * L ≤ Hierarchy.budget D a

theorem count_all (piece : Op → List Op) (inc : List Op) (L : Nat)
    (hl : Bound D a L) (hu : ∀ g, (piece g).length ≤ L) (hi : inc.length ≤ L) :
    Count order piece inc (Hierarchy.budget D a) := by
  have ht := Wiring.flat_length order piece L hu
  rw [List.length_flatMap] at ht
  have hh := Nat.mul_le_mul_right L order_bound
  unfold Count Bound at *
  omega

def test (K : Nat) (P : Word Op (Hierarchy.s a) b) (β : Dye) : Prop :=
  Simple K a P.name ∨ HasWord dictionary P β

/-- We need implementation of three operations, measured at the new
    physical letter level. The scheduler, address space, permanence of
    the tap invariant, and final cycle are not assumed. -/
def Blocks (K D : Nat) :=
  ∀ p r a k b (sz : b = dim p k r) (t : Taps p k) (P : Word Op (Hierarchy.s a) b),
    P.act = fire sz t → Ready K p k a t P.name →
    (∀ i, legal (P.name i)) → (∀ i, P.name i = .ring ↔ i.val = 0) →
    2*Hierarchy.threshold D ≤ a → 2*a+5 ≤ p → Hierarchy.s (a/2)+23+1 ≤ p →
    let sz' := extend sz (Hierarchy.s a)
    let t' := grow a t
    let act := fire sz' t'
    ∃ (L : Nat) (fixup inc : List Op) (dispatch : Op → List Op),
      Bound D a L ∧ 1+fixup.length ≤ L ∧ inc.length ≤ L ∧
      (∀ g, (dispatch g).length ≤ L) ∧
      (∀ g ∈ fixup, Ordinary g) ∧ (∀ g ∈ inc, Ordinary g) ∧
      (∀ g ∈ ord, ∀ u ∈ dispatch g, Ordinary u) ∧
      (∀ β x, Assembler.run act β fixup x =
        follow a sz' t' none (Sweep.repairWord a (Wiring.width a)) x) ∧
      (∀ β i y, Assembler.run act β inc (pack (i,y)) =
        pack (tick (Nat.two_pow_pos (Hierarchy.s a)) i,y)) ∧
      ∀ β, test K P β → ∀ g ∈ ord, Selected P act dispatch β g

theorem blocks_plan {K D : Nat} (h : Blocks K D) :
    PlanLaw dictionary D (Reduction.tracked (layout K)) := by
  intro p r a b P hP hlarge hp hregion
  obtain ⟨_,hv,hzero,k,sz,t,he,hr⟩ := hP
  have ha : 0 < a := by unfold Hierarchy.threshold at hlarge; omega
  let sz' := extend sz (Hierarchy.s a)
  let t' := grow a t
  let act := fire sz' t'
  obtain ⟨L,fixup,inc,dispatch,hL,hf,hi,hd,ofix,oinc,odis,hfix,hinc,hdis⟩ :=
    h p r a k b sz t P he hr hv hzero hlarge hp hregion
  let piece := fun g : Op => if g = .ring then .ring :: fixup else dispatch g
  have hpiece (g) : (piece g).length ≤ L := by
    unfold piece
    split
    · rw [List.length_cons]; omega
    · exact hd g
  have hord (g) (hg : g ∈ ord) : piece g = dispatch g :=
    ite_eq_right (in_ord.mp hg).1
  have both (β) (htest : test K P β) : Pulses P act order piece inc β := by
    refine ⟨?_,hinc β⟩
    intro g hg i y
    rcases List.mem_cons.mp hg with rfl|hg
    · have hsing := selected_ring sz ha hp t (hr.1 _ (Nat.le_refl _)) β i y
      have hh : piece .ring = .ring :: fixup := ite_eq_left rfl
      rw [hh,show Assembler.run act β (.ring :: fixup) (pack (i,y)) =
        Assembler.run act β fixup (act β .ring (pack (i,y))) from rfl]
      rw [hfix]
      simp only [hzero i,he]
      exact hsing
    · rw [hord g hg]
      exact hdis β htest g hg i y
  refine ⟨act,.nop,order,piece,inc,no_repeats,(fun i => in_order (hv i)),
    (fun β => nop sz' t' β),count_all _ _ _ hL hpiece hi,?_,?_⟩
  · have htail := emit_plain piece inc
      (by intro g hg; rw [hord g hg]; exact odis g hg) oinc
    have ht : ∀ g ∈ fixup ++ (ord.flatMap piece ++ inc), Ordinary g := by
      intro g hg
      exact (List.mem_append.mp hg).elim (ofix g) (htail g)
    have hb : body order piece inc = .ring :: (fixup ++ (ord.flatMap piece ++ inc)) := by
      simp [body,order,piece,List.append_assoc]
    rw [hb]
    exact track_step sz t P.name hr ha hregion _ ht
  · rcases hr.2 with h|h
    · exact .inl fun β => both β (.inl h.2)
    · exact .inr ⟨h, fun β hm => both β (.inr hm)⟩

theorem remaining (K C D : Nat) (hC : 16 ≤ C)
    (seed : Reduction.SeedPieces (layout K) C D) (blocks : Blocks K D) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  Reduction.remaining _ C D hC seed (blocks_plan blocks)

#print axioms blocks_plan
#check remaining
#print axioms remaining

#print axioms simple_lookup
#print axioms ready_step
#print axioms order_bound
#print axioms track_step
end ReturnFocus.Invariant
