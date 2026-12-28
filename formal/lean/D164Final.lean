import D9Low
import W9Long
import T12Bands
import T12Capacity
import T12Standard
import T12Stage
import T12Table

/- The two mixed words supply the full orbit and the fixed row supports
   on the same eight-phase net. The upper two bands use the original
   alphabet. All widths below count the three phase bits in n. -/
namespace ReturnFocus.D164Final
open scoped Classical
open T12Capacity (W U)
variable {n m : Nat}

def D : Nat := 164

theorem value : D = 164 := rfl
theorem strict : D < 182 := by decide

theorem maximum :
    max 159 (max (3+75+(21+20)) (max (3+100+(21+20))
      (max (3+W+24) (max (3+U+24) (max (3+121+21) (3+121+21)))))) = D := by
  decide

/-- Three trees transport the gate arguments. Both length bounds and
    both tree depths refer to the same filled suffix. -/
theorem standard_inner (lo : 4*3^7 ≤ m) (hi : m < 4*3^20) :
    Target.Realizable (3+m) (3+W+24) := by
  obtain ⟨p,r,hp,hu,fill,hr,hc⟩ := T12Bands.standard_fill (w:=W) lo hi (by decide)
  obtain ⟨h₁,h₂,logical,physical⟩ := T12Capacity.capacity hu hr
  rw [← fill]
  exact T12Standard.cycle hp hr hc h₁ h₂ logical physical

/-- The tree reader is used only for the final step. The cost is for
    the exact list of ordinary branches supplied to that step. -/
theorem short_inner (lo : 4*3^20 ≤ m) (hi : m < 4*3^186) :
    Target.Realizable (3+m) (3+U+24) := by
  obtain ⟨p,hp,hl,hh⟩ := D299.band_index lo
  obtain ⟨a,t,T,h⟩ := D300.root hp
  obtain ⟨hc,hw,ht⟩ := T12Capacity.short_capacity h (D299.below_index hl hi)
  obtain ⟨r,fill,hr,l,hread,hout,hlen⟩ := T12Bands.short_fill h hl hh ht hc
  rw [← fill]
  exact T12Stage.cycle h hr l hread hout hlen hw

theorem standard (lo : 4*3^7+3 ≤ n) (hi : n < 4*3^20+3) :
    Target.Realizable n 153 :=
  T12Bands.bounded standard_inner lo hi

theorem short (lo : 4*3^20+3 ≤ n) (hi : n < 4*3^186+3) :
    Target.Realizable n 164 :=
  T12Bands.bounded short_inner lo hi

theorem middle (lo : 4*3^186+3 ≤ n) (hi : n < 4*3^510+3) :
    Target.Realizable n 145 :=
  D210Bands.bounded (w:=121) T12Table.middle lo hi

theorem upper (lo : 4*3^510+3 ≤ n) : Target.Realizable n 145 :=
  D210Bands.tail (w:=121) W9Long.upper lo

theorem realizable : ∀ n : Nat, 1 ≤ n → Target.Realizable n 164 := by
  intro n _
  rcases Nat.lt_or_ge n (4*3^7+3) with h | h
  · exact D299.relax (D9Low.small h) (by decide)
  rcases Nat.lt_or_ge n (4*3^20+3) with u | u
  · exact D299.relax (standard h u) (by decide)
  rcases Nat.lt_or_ge n (4*3^186+3) with v | v
  · exact short u v
  rcases Nat.lt_or_ge n (4*3^510+3) with w | w
  · exact D299.relax (middle v w) (by decide)
  · exact D299.relax (upper w) (by decide)

theorem explicit_bound :
    ∃ d : Nat, d = 164 ∧ 1 ≤ d ∧ d < 182 ∧ ∀ n : Nat, 1 ≤ n → Target.Realizable n d :=
  ⟨D,value,by decide,strict,realizable⟩

/-- One fixed synchronous function on all n coordinates. The input count
    tests every coordinate, including the output coordinate itself. -/
theorem expanded :
    ∀ n : Nat, 1 ≤ n →
      ∃ f : (Fin n → Bool) → (Fin n → Bool),
        (((∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)) ∧
          ∃ x₀, ∀ y, ∃ k : Nat, ClockCycle.run f k x₀ = y) ∧
        ∀ i : Fin n,
          ((List.finRange n).filter (fun j => decide
            (∃ x : Fin n → Bool,
              f (fun u => if u = j then !(x u) else x u) i ≠ f x i))).length ≤ 164 :=
  realizable

#check D
#reduce D
#print axioms D
#check W
#reduce W
#print axioms W
#check U
#reduce U
#print axioms U
#check D9Low.small
#check T12Bands.bounded
#check T12Bands.standard_fill
#check T12Capacity.capacity
#check T12Standard.cycle
#check D300.root
#check T12Bands.short_fill
#check T12Capacity.short_capacity
#check T12Stage.cycle
#check T12Phase.split_bound
#check T12Table.middle
#check D210Bands.bounded
#check D210Bands.tail
#check W9Long.upper
#check D299.relax
#print axioms D9Low.small
#print axioms T12Bands.bounded
#print axioms T12Bands.standard_fill
#print axioms T12Capacity.capacity
#print axioms T12Standard.cycle
#print axioms D300.root
#print axioms T12Bands.short_fill
#print axioms T12Capacity.short_capacity
#print axioms T12Stage.cycle
#print axioms T12Phase.split_bound
#print axioms T12Table.middle
#print axioms D210Bands.bounded
#print axioms D210Bands.tail
#print axioms W9Long.upper
#print axioms D299.relax

#check value
#check strict
#check maximum
#check standard_inner
#check short_inner
#check standard
#check short
#check middle
#check upper
#check realizable
#check explicit_bound
#check expanded
#print axioms value
#print axioms strict
#print axioms maximum
#print axioms standard_inner
#print axioms short_inner
#print axioms standard
#print axioms short
#print axioms middle
#print axioms upper
#print axioms realizable
#print axioms explicit_bound
#print axioms expanded
end ReturnFocus.D164Final
