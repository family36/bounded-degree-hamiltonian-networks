import T12Control
import W9StageCore
import U11Core
import U11Growth

namespace ReturnFocus.T12Stage
open ClockCycle Locality Bridge Assembler Dispatch
open Hierarchy (s)
open D300Cert (Piece branches toBranch out want)
open D300 (Root Covers stageCost gates)
open W9Stage (filtered_cover seed_product)
open scoped Classical
variable {Γ : Type} {p r a t T w H : Nat}

/-- The reader must return a word for every borrowed port. -/
def Compiles (a p r H T : Nat) (act : Act (Op ⊕ Γ) (s a + Reduction.W p r)) : Prop :=
  ∀ (e : Formula.Expr (s a)), U11Formula.Cert H e →
    T12Control.Test a (Route.sz p r) act (2 + 8 * 4^H * (2*T+1))
      (fun i => Formula.val (binary i) e)

/-- A single filtered list determines both the lengths and the tests.
    The original witness supplies the expression and its precise predicate. -/
theorem filtered_reads (act : Act (Op ⊕ Γ) (s a + Reduction.W p r))
    (compile : Compiles a p r H T act)
    (l : List (Piece (s a))) (hread : ∀ u ∈ l, U11Formula.Reads H u.2) :
    T12Control.Reads a (Route.sz p r) act (2 + 8 * 4^H * (2*T+1)) (branches l) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨hm,ho⟩ := List.mem_filter.mp hv
  obtain ⟨e,cert,hval⟩ := hread v hm
  have eq : (toBranch v).onBit = fun i => Formula.val (binary i) e := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (hval _).symm
  refine ⟨of_decide_eq_true ho,?_⟩
  rw [eq]
  exact compile e cert

/-- No table is read from the extended alphabet. Build a tower using
    one old seed and one terminal word, with a common dye at both levels. -/
theorem full (h : Root p a t T) (hr : r < 10*3^p)
    (l : List (Piece (s a))) (hread : ∀ u ∈ l, U11Formula.Reads (19+U11Formula.g t) u.2)
    (hout : ∀ x, out x l = want (fun _ => True)
      (fun z => D300Word.reader h.size hr (value (s a) z)) x)
    (hlen : stageCost a ((branches l).length *
      (2 * (2 + 8 * 4^(19+U11Formula.g t) * (2*T+1) + gates a))) ≤ 2^w)
    (act : Act (Op ⊕ Γ) (s a + Reduction.W p r))
    (hold : ∀ β g, act β (.inl g) = StepAct a (Route.sz p r) (SeedLower.Hooks p) β g)
    (compile : Compiles a p r (19+U11Formula.g t) T act) :
    ∃ next : List (Op ⊕ Γ), next.length ≤ 2^w ∧ ∀ β,
      Full (net (interp (make w act (.inl .nop) next) β)) (2^(w+(s a+Reduction.W p r))) := by
  obtain ⟨old,ho,same,e,d,h1,h2,he⟩ := seed_product h hr
  have cv : Covers (D300.initial p r a old) (branches l) := by
    rw [same]
    exact filtered_cover h.size hr l hout
  have ha := h.bounds.1
  obtain ⟨next,hn,ok⟩ := T12Control.assemble_stage (Route.sz p r) (SeedLower.Hooks p)
    (PhysicalRing.free_initial a p) (by omega) h.bounds.2.1 act hold old ho (branches l)
    (filtered_reads act compile l hread) cv hlen
  refine ⟨next,hn,?_⟩
  intro β
  have base : Tower (interp (D300.initial p r a old) β) := .base _ e d h1 h2 (he β)
  exact net_full _ (Tower.more _ _ base (ok β)).good

#check Compiles
#check filtered_reads
#check seed_product
#check filtered_cover
#check T12Control.assemble_stage
#check Tower.base
#check Tower.more
#check Tower.good
#check net_full
#check full
#print axioms Compiles
#print axioms filtered_reads
#print axioms seed_product
#print axioms filtered_cover
#print axioms T12Control.assemble_stage
#print axioms Tower.base
#print axioms Tower.more
#print axioms Tower.good
#print axioms net_full
#print axioms full
end ReturnFocus.T12Stage
