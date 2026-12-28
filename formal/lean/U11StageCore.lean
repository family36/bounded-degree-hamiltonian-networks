import W9StageCore
import U11Core
import U11Growth

/- The compressed test for an ordinary piece uses the original reader
   and hardware. Idle addresses and the seed ring are handled separately. -/
namespace ReturnFocus.U11Stage
open ClockCycle Bridge Locality PhysicalRing OpCodes Invariant
open Hierarchy (s)
open D300Cert (Piece branches toBranch out want)
open D300 (Root Covers Reads stageCost gates)
open W9Stage (filtered_cover seed_product)
open scoped Classical
variable {p r a t T w : Nat}

/-- A piece supplies the expression, then each port gets one physical test.
    The test is shared across dyes, addresses and data values. -/
theorem filtered_reads (p r : Nat) (l : List (Piece (s a)))
    (hread : ∀ u ∈ l, U11Formula.Reads (19+U11Formula.g t) u.2) :
    Reads a (Route.sz p r) (SeedLower.Hooks p)
      (224 * (4*s a+1) * 4^(19+U11Formula.g t)) (fun _ => True) (branches l) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨hm,ho⟩ := List.mem_filter.mp hv
  obtain ⟨e,cert,hval⟩ := hread v hm
  have eq (i : Fin (2^(s a))) :
      (toBranch v).onBit i = Formula.val (binary i) e := by
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (hval _).symm
  refine ⟨of_decide_eq_true ho,?_⟩
  intro z
  obtain ⟨q,hq,oq,eqn⟩ := U11Formula.compile_expr_tight a _ e cert z
  refine ⟨q,hq,oq,?_⟩
  intro β _ i y
  rw [eq]
  exact eqn (Route.sz p r) (SeedLower.Hooks p) β i y

/-- The post-filter bound, exact hit list and tests all use branches l. -/
theorem cycle (h : Root p a t T) (hr : r < 10*3^p)
    (l : List (Piece (s a))) (hread : ∀ u ∈ l, U11Formula.Reads (19+U11Formula.g t) u.2)
    (hout : ∀ x, out x l = want (fun _ => True)
      (fun z => D300Word.reader h.size hr (value (s a) z)) x)
    (hlen : stageCost a ((branches l).length *
      (2 * (224 * (4*s a+1) * 4^(19+U11Formula.g t) + gates a))) ≤ 2^w)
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

#check U11Formula.g
#print axioms U11Formula.g
#check U11Formula.Reads
#print axioms U11Formula.Reads
#check U11Formula.compile_expr_tight
#print axioms U11Formula.compile_expr_tight
#check D300.Test
#print axioms D300.Test
#check D300.Reads
#print axioms D300.Reads
#check filtered_cover
#print axioms filtered_cover
#check seed_product
#print axioms seed_product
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
#check filtered_reads
#print axioms filtered_reads
#check cycle
#print axioms cycle
end ReturnFocus.U11Stage
