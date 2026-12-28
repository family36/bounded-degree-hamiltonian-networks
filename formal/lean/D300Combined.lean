import D300Beyond
import D300Word
import D300Fields
import BridgeSeedClosed

/- The six-section word, the physical formula compiler, the two width
   schedules and the small construction share this interface.
   The four- and six-section words may differ. -/
namespace ReturnFocus.D300
open ReturnFocus.Hierarchy

theorem physical_compiler : Compiler D300Formula.D :=
  D300Formula.compile_expr_300

theorem middle_closed : Middle := by
  intro n _ hi
  exact BridgeSeed.small n (Nat.lt_of_lt_of_le hi (by decide : 4*3^20 ≤ 12*3^19))

/-- The concrete *same* padded word discharges legal shape and product. -/
theorem concrete_seed {p r a t T : Nat} (h : Root p a t T) (hr : r < 10*3^p)
    (hread : FormulaCover D300Formula.D t (D300Word.seed h.size hr (s a))) :
    FormulaSeed D300Formula.D p r a t := by
  obtain ⟨lower,upper⟩ := D300Word.bounds p r
  obtain ⟨old,eq,ho⟩ := D300Word.onlyRing h.size hr lower upper
  have same : D300Word.seed h.size hr (s a) = initial p r a old := by
    rw [D300Word.seed,eq]
    rfl
  refine ⟨old,ho,?_,?_⟩
  · rw [← same]
    exact ⟨D300Word.encode h.size hr,D300Word.decode h.size hr,
      fun x => (D300Word.inverse h.size hr x).1,
      fun x => (D300Word.inverse h.size hr x).2,
      D300Word.product h.size hr h.lower⟩
  · rw [← same]
    exact hread

/-- Both exterior ranges are unconditional. The upper boundary is a
    symbolic integer, never enumerated or reduced to a numeral. -/
theorem exterior (n : Nat) (hn : n < 4*3^20 ∨ 4*3^cutoff ≤ n) :
    Target.Realizable n 300 := by
  rcases hn with hl | hh
  · exact BridgeSeed.small n (Nat.lt_of_lt_of_le hl (by decide : 4*3^20 ≤ 12*3^19))
  · exact beyond hh

/-- The reader must supply a bounded-depth cover of every address
    of the six-section word on the intervening band. -/
theorem combined
    (reader : ∀ p r a t T (h : Root p a t T), p < cutoff →
      ∀ (hr : r < 10*3^p), 10*3^p < 16*(2*3^p/3-64) →
        D300.FormulaCover D300Formula.D t (D300Word.seed h.size hr (s a))) :
    ∀ n, 1 ≤ n → Target.Realizable n 300 := by
  apply combine_band middle_closed physical_compiler
  intro p r a t T h hi hr hc
  exact concrete_seed h hr (reader p r a t T h hi hr hc)

#check physical_compiler
#check middle_closed
#check concrete_seed
#check exterior
#check combined
#print axioms physical_compiler
#print axioms middle_closed
#print axioms concrete_seed
#print axioms exterior
#print axioms combined
end ReturnFocus.D300