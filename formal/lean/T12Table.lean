import U11StageCore
import U11Capacity
import U11Join
import W9Long

/- One additional ROM step for the upper part of the short band.
   Both stages use the original alphabet, dictionary and physical taps. -/
namespace ReturnFocus.T12Table
open Locality PhysicalRing OpCodes Invariant Assembler Bridge
open Hierarchy (s)
open D300
open D300Cert (branches)
open W9Stage (seed_product filtered_length filtered_cover)
open D243 (PhysicalCycle)
open scoped Classical
variable {p a t T r m : Nat}

/-- Preserve the actual first-stage list before choosing a dye.
    The available taps are those of exactly this compiled code. -/
theorem prepared (h : Root p a t T) (hu : p < 510) (hr : r < 10*3^p) :
    Available 4 (grow a (SeedLower.Hooks p)) ∧
    ∃ next : List Op, Plain next ∧
      Compiled dictionary p
        (code (s 4) (extend (Route.sz p r) (s a)) (grow a (SeedLower.Hooks p)) next) := by
  have ha := h.bounds.1
  have free : Available a (SeedLower.Hooks p) := fun j _ => free_initial j p
  refine ⟨free.grow_lt (by omega), ?_⟩
  obtain ⟨l,hlen,hread,hout⟩ := U11Join.pieces h hr
  have cost := U11Capacity.fits (Nat.le_trans (filtered_length l) hlen)
    (U11Capacity.short_capacity h hu).1
  have room := Nat.le_trans cost
    (show 2^U11Capacity.U ≤ 2^(s 4) by decide)
  have shorter : s 4 < s a := by
    have := h.lower
    have := h.size
    rw [show s 4 = 162 by decide]
    omega
  obtain ⟨old,ho,same,e,d,h1,h2,he⟩ := seed_product h hr
  have hb : Compiled dictionary p (initial p r a old) := .base _ e d h1 h2 he
  have cv : Covers (initial p r a old) (branches l) := by
    rw [same]
    exact filtered_cover h.size hr l hout
  obtain ⟨next,hn,ok⟩ := assemble_stage (Route.sz p r) (SeedLower.Hooks p)
    (free _ (Nat.le_refl a)) (by omega) h.bounds.2.1 old ho (branches l)
    (U11Stage.filtered_reads p r l hread) cv room
  exact ⟨next,hn,.formula _ _ hb shorter (fun β => ok β trivial)⟩

/-- The width 121 is the existing terminal width. At p = 186 the
    dictionary condition s 4 + 23 + 1 ≤ p is tight. -/
theorem cycle (h : Root p a t T) (hp : 186 ≤ p) (hu : p < 510) (hr : r < 10*3^p) :
    PhysicalCycle (121+s 4+s a+(2*3^p+64+r)) 121 := by
  obtain ⟨hf,next,hn,hc⟩ := prepared h hu hr
  have cost : tableCost 4 ≤ 2^121 :=
    Nat.le_trans (table_exp 4) (Nat.pow_le_pow_right (by decide) (by decide))
  have fits : s 4+23+1 ≤ p := hp
  obtain ⟨last,_,compiled⟩ := W9Long.table_step
    (extend (Route.sz p r) (s a)) (grow a (SeedLower.Hooks p)) next hf hn hc
    (by decide) (by omega) fits cost (by decide)
  rw [← Reduction.width_eq p r,Nat.add_assoc,Nat.add_assoc]
  exact W9Long.terminal _ _ last compiled

/-- Fix the full prefix before filling the suffix. The three phase
    coordinates lie outside m. -/
theorem middle (lo : 4*3^186 ≤ m) (hi : m < 4*3^510) : PhysicalCycle m 121 := by
  obtain ⟨p,hp,hl,hh⟩ := D299.band_index lo
  obtain ⟨a,t,T,h⟩ := root (show 20 ≤ p by omega)
  have reserve : 121+s 4+s a < 192*p := by
    have := h.upper
    rw [show s 4 = 162 by decide]
    omega
  obtain ⟨r,he,hr,_⟩ := fill20 h.size hl hh reserve
  rw [← he]
  exact cycle h hp (D299.below_index hl hi) hr

#check U11Capacity.short_capacity
#check U11Capacity.fits
#check U11Join.pieces
#check filtered_length
#check seed_product
#check filtered_cover
#check U11Stage.filtered_reads
#check assemble_stage
#check Compiled.base
#check Compiled.formula
#check free_initial
#check Available.grow_lt
#check table_exp
#check W9Long.table_step
#check W9Long.terminal
#check Reduction.width_eq
#check D299.band_index
#check D299.below_index
#check root
#check fill20
#check PhysicalCycle
#check prepared
#check cycle
#check middle
#print axioms U11Capacity.short_capacity
#print axioms U11Capacity.fits
#print axioms U11Join.pieces
#print axioms filtered_length
#print axioms seed_product
#print axioms filtered_cover
#print axioms U11Stage.filtered_reads
#print axioms assemble_stage
#print axioms Compiled.base
#print axioms Compiled.formula
#print axioms free_initial
#print axioms Available.grow_lt
#print axioms table_exp
#print axioms W9Long.table_step
#print axioms W9Long.terminal
#print axioms Reduction.width_eq
#print axioms D299.band_index
#print axioms D299.below_index
#print axioms root
#print axioms fill20
#print axioms PhysicalCycle
#print axioms prepared
#print axioms cycle
#print axioms middle
end ReturnFocus.T12Table
