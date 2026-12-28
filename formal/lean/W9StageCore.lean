import D243Physical
import D300CertFormula

/- Keep the actual list through filtering, pointwise decoding, and stage assembly. -/
namespace ReturnFocus.W9Stage
open ClockCycle Bridge Locality PhysicalRing OpCodes Invariant
open Hierarchy (s)
open Formula (Bits)
open D300Cert (Piece branches toBranch out want hits_eq)
open D300 (Root Plain Covers Reads stageCost gates)
open scoped Classical
variable {p r a t T w : Nat}

theorem filtered_length (l : List (Piece (s a))) :
    (branches l).length ≤ l.length := by
  rw [branches, List.length_map]
  exact List.length_filter_le _ l

/-- The entire hit list is specified, including multiplicities. Both idle
    and ring addresses produce no hits, and the ring is run separately. -/
theorem filtered_cover (hp : 20 ≤ p) (hr : r < 10*3^p)
    (l : List (Piece (s a))) (hout : ∀ x, out x l = want (fun _ => True)
      (fun z => D300Word.reader hp hr (value (s a) z)) x) :
    Covers (D300Word.seed hp hr (s a)) (branches l) := by
  let P := D300Word.seed hp hr (s a)
  have read (i : Fin (2^(s a))) :
      D300Word.reader hp hr (value (s a) (binary i)) = P.name i := by
    rw [D300Word.name_eq]
    exact congrArg (D300Word.reader hp hr) (congrArg Fin.val (num_binary i))
  change Covers P _
  intro i
  rw [hits_eq, hout, want, read]
  by_cases hn : P.name i = .nop
  · right
    simp [hn]
  left
  by_cases hg : P.name i = .ring
  · simp [hg]
  have ho : Ordinary (P.name i) := ⟨hg,(D300Word.legal hp hr i).1⟩
  simp [hn,hg,ho]

/-- Pick the expression before the port and the physical test before the dye. -/
theorem filtered_reads (p r : Nat) (l : List (Piece (s a)))
    (hread : ∀ u ∈ l, D300Formula.Reads (19+4*t) u.2) :
    Reads a (Route.sz p r) (SeedLower.Hooks p)
      (224 * (4*s a+1) * 4^(19+4*t)) (fun _ => True) (branches l) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨hm,ho⟩ := List.mem_filter.mp hv
  obtain ⟨e,hd,hval⟩ := hread v hm
  have eq (i : Fin (2^(s a))) :
      (toBranch v).onBit i = Formula.val (binary i) e := by
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (hval _).symm
  refine ⟨of_decide_eq_true ho,?_⟩
  intro z
  obtain ⟨q,hq,oq,eqn⟩ := D300Formula.compile_expr_tight a _ e hd z
  refine ⟨q,hq,oq,?_⟩
  intro β _ i y
  rw [eq]
  exact eqn (Route.sz p r) (SeedLower.Hooks p) β i y

/-- The product law refers to exactly the seed whose addresses are read. -/
theorem seed_product (h : Root p a t T) (hr : r < 10*3^p) :
    ∃ old : List Op, Plain old ∧
      D300.initial p r a old = D300Word.seed h.size hr (s a) ∧
      D300.ProductLaw (D300.initial p r a old) := by
  obtain ⟨old,he,ho⟩ := D300Word.onlyRing h.size hr (D300Word.bounds p r).1
    (D300Word.bounds p r).2
  have same : D300.initial p r a old = D300Word.seed h.size hr (s a) := by
    rw [D300Word.seed,he]
    rfl
  refine ⟨old,ho,same,?_⟩
  rw [same]
  exact ⟨D300Word.encode h.size hr, D300Word.decode h.size hr,
    fun x => (D300Word.inverse h.size hr x).1, fun x => (D300Word.inverse h.size hr x).2,
    D300Word.product h.size hr h.lower⟩

/-- The capacity premise is for this very list after the ordinary filter. -/
theorem cycle (h : Root p a t T) (hr : r < 10*3^p)
    (l : List (Piece (s a))) (hread : ∀ u ∈ l, D300Formula.Reads (19+4*t) u.2)
    (hout : ∀ x, out x l = want (fun _ => True)
      (fun z => D300Word.reader h.size hr (value (s a) z)) x)
    (hlen : stageCost a ((branches l).length *
      (2 * (224 * (4*s a+1) * 4^(19+4*t) + gates a))) ≤ 2^w)
    (hw : w < s a) : D243.PhysicalCycle (w+s a+(2*3^p+64+r)) w := by
  obtain ⟨old,ho,same,e,d,h1,h2,he⟩ := seed_product h hr
  have hb : Compiled dictionary p (D300.initial p r a old) := .base _ e d h1 h2 he
  have cv : Covers (D300.initial p r a old) (branches l) := by
    rw [same]
    exact filtered_cover h.size hr l hout
  have ha := h.bounds.1
  obtain ⟨next,_,ok⟩ := D300.assemble_stage (Route.sz p r) (SeedLower.Hooks p)
    (free_initial a p) (by omega) h.bounds.2.1 old ho (branches l)
    (filtered_reads p r l hread) cv hlen
  have compiled := Compiled.formula _ _ hb hw (fun β => ok β trivial)
  obtain ⟨β,_,hf,_⟩ := glue99 compiled (D300.written _ _ _ _)
  rw [← Reduction.width_eq p r,Nat.add_assoc]
  exact D243.pack_cycle _ _ (D300.code w _ _ next) rfl β hf

#check hits_eq
#print axioms hits_eq
#check D300Word.name_eq
#print axioms D300Word.name_eq
#check num_binary
#print axioms num_binary
#check D300Word.legal
#print axioms D300Word.legal
#check D300Formula.compile_expr_tight
#print axioms D300Formula.compile_expr_tight
#check D300Word.bounds
#print axioms D300Word.bounds
#check D300Word.onlyRing
#print axioms D300Word.onlyRing
#check D300Word.inverse
#print axioms D300Word.inverse
#check D300Word.product
#print axioms D300Word.product
#check Root.bounds
#print axioms Root.bounds
#check free_initial
#print axioms free_initial
#check D300.assemble_stage
#print axioms D300.assemble_stage
#check Compiled.base
#print axioms Compiled.base
#check Compiled.formula
#print axioms Compiled.formula
#check D300.written
#print axioms D300.written
#check glue99
#print axioms glue99
#check Reduction.width_eq
#print axioms Reduction.width_eq
#check D243.pack_cycle
#print axioms D243.pack_cycle
#check filtered_length
#print axioms filtered_length
#check filtered_cover
#print axioms filtered_cover
#check filtered_reads
#print axioms filtered_reads
#check seed_product
#print axioms seed_product
#check cycle
#print axioms cycle

end ReturnFocus.W9Stage
