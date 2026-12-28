import D210Bands
import U11Capacity
import U11Join
import W9StageCore

/- Reinsert the three phase bits only after filling the machine.
   A short branch uses the same remainder and the same list of pieces for
   the output equation, the test certificates and the physical cost. -/
namespace ReturnFocus.T12Bands
open ClockCycle (value)
open Hierarchy (s)
open D300 (Root stageCost gates)
open D300Cert (Piece branches out want)
open scoped Classical
variable {m n a b d p t T w q : Nat}

/-- Both band endpoints include all three bits of the eight-phase net. -/
theorem bounded (build : ∀ {m : Nat}, a ≤ m → m < b → Target.Realizable (3+m) d)
    (lo : a+3 ≤ n) (hi : n < b+3) : Target.Realizable n d := by
  obtain ⟨he,hl⟩ := D210Bands.reserve lo
  have hu : n-3 < b := by omega
  rw [he]
  exact build hl hu

/-- Fix the clock before choosing the suffix. Only the remainder returned
    here can be used to evaluate the two expansion costs. -/
theorem standard_fill (lo : 4*3^7 ≤ m) (hi : m < 4*3^20) (hw : w+64 ≤ 2*3^7) :
    ∃ p r, 7 ≤ p ∧ p ≤ 19 ∧ w+(2*3^p+64+r) = m ∧
      r < 10*3^p ∧ 10*3^p < 16*(2*3^p/3-64) := by
  obtain ⟨p,hp,hl,hh⟩ := D299.band_index lo
  have hu : p ≤ 19 := by have := D299.below_index hl hi; omega
  have hw' := Nat.le_trans hw (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hp))
  obtain ⟨r,fill,hr,hc⟩ := U11Capacity.fill hp hl hh hw'
  exact ⟨p,r,hp,hu,fill,hr,hc⟩

/-- The exact list is filtered only after certifying all its pieces. -/
theorem short_fill (h : Root p a t T) (lo : 4*3^p ≤ m) (hi : m < 12*3^p)
    (reserve : w + s a < 192*p)
    (cost : stageCost a (DWordCap.B * 2 * (q + gates a)) ≤ 2^w) :
    ∃ r, w+s a+(2*3^p+64+r) = m ∧ ∃ hr : r < 10*3^p, ∃ l : List (Piece (s a)),
      (∀ u ∈ l, U11Formula.Reads (19+U11Formula.g t) u.2) ∧
      (∀ x, out x l = want (fun _ => True)
        (fun z => D300Word.reader h.size hr (value (s a) z)) x) ∧
      stageCost a ((branches l).length * (2 * (q + gates a))) ≤ 2^w := by
  obtain ⟨r,fill,hr,_⟩ := D300.fill20 h.size lo hi reserve
  obtain ⟨l,hlen,hread,hout⟩ := U11Join.pieces h hr
  refine ⟨r,fill,hr,l,hread,hout,?_⟩
  have hn := Nat.le_trans (W9Stage.filtered_length l) hlen
  have hm := Nat.mul_le_mul_right (2 * (q + gates a)) hn
  rw [Nat.mul_assoc DWordCap.B] at cost
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hm _) _) cost

#check D210Bands.reserve
#check D299.band_index
#check D299.below_index
#check U11Capacity.fill
#check D300.fill20
#check U11Join.pieces
#check W9Stage.filtered_length
#print axioms D210Bands.reserve
#print axioms D299.band_index
#print axioms D299.below_index
#print axioms U11Capacity.fill
#print axioms D300.fill20
#print axioms U11Join.pieces
#print axioms W9Stage.filtered_length
#check bounded
#check standard_fill
#check short_fill
#print axioms bounded
#print axioms standard_fill
#print axioms short_fill
end ReturnFocus.T12Bands
