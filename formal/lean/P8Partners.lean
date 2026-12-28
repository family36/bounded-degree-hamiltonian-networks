import P8Swap

/-!
Match the involution to Locality.edge and Locality.source. These facts hold
for arbitrary tape lengths and taps, including empty and truncated blocks.
-/
namespace ReturnFocus.P8Swap
open Locality

variable {p k r : Nat} {a : Cell p}

theorem extra_edge (t : Taps p k) (r : Nat) (hm : a.val % 3 ≠ 0) (hu : 64 ≤ idx a) :
    edge t r a = .extra (suffixSlot r (idx a)) := by
  have hn := Nat.not_lt.mpr hu
  unfold idx at hn ⊢
  simp [edge, hm, hn]

theorem active_extra (t : Taps p k) (h : Active r a) :
    ∃ vs, edge t r a = .extra vs :=
  ⟨_, extra_edge t r h.1 h.2.1⟩

theorem active_ne (h : Active r a) : a ≠ residue p 0 := by
  intro he
  have hv : a.val = 0 := by rw [he]; exact Nat.zero_mod _
  exact h.1 (by rw [hv])

/-- Exactly the cells with two actual leading suffix slots are active. -/
theorem active_iff (t : Taps p k) :
    Active r a ↔ ∃ (vs : Fin 16 → Option (Fin r)) (x y : Fin r),
      edge t r a = .extra vs ∧ vs 0 = some x ∧ vs 1 = some y := by
  constructor
  · intro h
    have hy : 16 * (idx a - 64) + (1 : Fin 16).val < r := h.2.2
    have hx : 16 * (idx a - 64) + (0 : Fin 16).val < r := by
      change 16 * (idx a - 64) + 1 < r at hy
      change 16 * (idx a - 64) + 0 < r
      omega
    exact ⟨_, ⟨_,hx⟩, ⟨_,hy⟩, extra_edge t r h.1 h.2.1,
      by simp only [suffixSlot, dite_eq_left hx],
      by simp only [suffixSlot, dite_eq_left hy]⟩
  · rintro ⟨vs,x,y,he,_,hy⟩
    have hm : a.val % 3 ≠ 0 := by
      intro h
      cases ht : t a <;> simp [edge,h,ht] at he
    have hu : 64 ≤ idx a := by
      apply Nat.le_of_not_lt
      intro hs
      unfold idx at hs
      simp [edge,hm,hs] at he
    rw [extra_edge t r hm hu] at he
    cases he
    refine ⟨hm,hu,?_⟩
    by_cases hv : 16 * (idx a - 64) + (1 : Fin 16).val < r
    · exact hv
    · simp only [suffixSlot, dite_eq_right hv] at hy
      contradiction

def slot (high : Bool) : Fin 16 := ⟨high.toNat, by have := high.toNat_le; omega⟩

theorem active_source (t : Taps p k) (h : Active r a) (high : Bool) :
    (edge t r a).source p (slot high) = .tape (wire k h high) := by
  have hv : 16 * (idx a - 64) + (slot high).val < r := by
    change start a + high.toNat < r
    have := high.toNat_le
    have := h.2.2
    omega
  rw [extra_edge t r h.1 h.2.1]
  simp only [Edge.source, suffixSlot, dite_eq_left hv]
  rfl

theorem active_move (t : Taps p k) (h : Active r a) (high : Bool) :
    ∃ j : Fin (k+r), S (.cell a high : Site p k r) = .tape j ∧
      ∃ b, source t (.cell a high : Site p k r) (.mask b) = .tape j :=
  ⟨wire k h high, S_active h high, slot high, active_source t h high⟩

/-- For every inactive cell the only possible sources are its first
slot and the unused dummy. This includes clock and reserved edges. -/
theorem inactive_mask (t : Taps p k) (h : ¬ Active r a) (b : Fin 16) :
    (edge t r a).source p b = (edge t r a).source p 0 ∨
    (edge t r a).source p b = .y 0 := by
  by_cases hm : a.val % 3 = 0
  · left
    cases ht : t a <;> simp [edge,hm,ht,Edge.source]
  by_cases hu : idx a < 64
  · left
    unfold idx at hu
    simp [edge,hm,hu,Edge.source]
  have hn := Nat.le_of_not_lt hu
  by_cases hb : b = 0
  · exact .inl (by rw [hb])
  right
  have hv : ¬ 16 * (idx a - 64) + b.val < r := by
    change ¬ start a + b.val < r
    have hl : ¬ start a + 1 < r := fun e => h ⟨hm,hn,e⟩
    have hp : b.val ≠ 0 := fun e => hb (Fin.ext e)
    omega
  rw [extra_edge t r hm hn]
  simp only [Edge.source,suffixSlot,dite_eq_right hv]

theorem wire_encode (h : Active r a) (high : Bool) :
    (encode (.tape (wire k h high) : Site p k r)).val =
      k + (2 * 3^p + 64) + start a + high.toNat := by
  have hn : ¬ (wire k h high).val < k := by unfold wire; simp
  simp only [encode, dite_eq_right hn]
  change k + (start a + high.toNat) + (2 * 3^p + 64) = _
  omega

theorem S_prefix (j : Fin (k+r)) (hj : j.val < k) :
    S (.tape j : Site p k r) = .tape j := by
  apply S_free
  rintro ⟨_,a,h,high,_,rfl⟩
  change k + (start a + high.toNat) < k at hj
  omega

#check active_extra
#check active_ne
#check active_iff
#check active_source
#check active_move
#check inactive_mask
#check wire_encode
#check S_prefix
#print axioms extra_edge
#print axioms active_extra
#print axioms active_ne
#print axioms active_iff
#print axioms active_source
#print axioms active_move
#print axioms inactive_mask
#print axioms wire_encode
#print axioms S_prefix
end ReturnFocus.P8Swap
