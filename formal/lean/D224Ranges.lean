import D243Physical

/- Three phase bits are reserved only on the two physical-program bands.
   The old terminal word is constructed after the new size is known. -/
namespace ReturnFocus.D224
open ClockCycle Bridge Locality Assembler SeedLower BridgeSeed
open D243 (PhysicalCycle)
variable {n : Nat}

theorem small_remainder (lo : 225 ≤ n) (hi : n ≤ 300) :
    ∃ r, 32 ≤ r ∧ r ≤ 107 ∧ n = 75+(2*3^3+64+r) ∧
      r < 10*3^3 ∧ 64+r ≤ 16*3^3 := by
  exact ⟨n-(75+(2*3^3+64)),by omega,by omega,by omega,by omega,by omega⟩

theorem third (lo : 225 ≤ n) (hi : n ≤ 300) : Target.Realizable n 194 := by
  obtain ⟨r,_,_,he,hr,hc⟩ := small_remainder lo hi
  obtain ⟨h,hh,hh',_⟩ := SeedIndex.regular (64+r) (3^3-1)
  obtain ⟨h1,h2⟩ := fit fits4 (by decide) (by decide) hr hh' (grouped hc)
  let β : Dye := fun _ => false
  have hf := cycle (compatible hc) hh h1 h2 β
  rw [he,← Reduction.width_eq 3 r]
  exact D299.from_degree hf (combined _ _ _ _ _)

theorem small (hi : n < 8912) : Target.Realizable n 224 := by
  by_cases h : n ≤ 224
  · exact D299.relax (D299.addition n) h
  by_cases h3 : n ≤ 300
  · exact D299.relax (third (by omega) h3) (by decide)
  by_cases h4 : n < 1111
  · exact D299.relax (D299.low_band fits4 (p:=4) (by decide) (by decide)
      (by omega) (by omega)) (by decide)
  by_cases h5 : n < 3080
  · exact D299.relax (D299.low_band fits7 (p:=5) (by decide) (by decide)
      (by omega) (by omega)) (by decide)
  exact D299.relax (D299.low_band fits7 (p:=6) (by decide) (by decide)
    (by omega) (by omega)) (by decide)

theorem reserve_standard (lo : 8912 ≤ n) (hi : n < 4*3^20+3) :
    n = 3+(n-3) ∧ PhysicalCycle (n-3) 200 :=
  ⟨by omega,D243.standard (by omega) (by omega)⟩

theorem reserve_short (lo : 4*3^20+3 ≤ n) (hi : n < 4*3^510) :
    n = 3+(n-3) ∧ PhysicalCycle (n-3) 199 :=
  ⟨by omega,D243.short (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le n 3) hi)⟩

theorem upper (lo : 4*3^510 ≤ n) : Target.Realizable n 220 := D299.upper lo

#check small_remainder
#check third
#check small
#check reserve_standard
#check reserve_short
#check upper
#print axioms small_remainder
#print axioms third
#print axioms small
#print axioms reserve_standard
#print axioms reserve_short
#print axioms upper
end ReturnFocus.D224
