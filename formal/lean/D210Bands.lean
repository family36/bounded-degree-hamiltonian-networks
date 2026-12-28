import D224Final

/- The physical word acts on m = n - 3 bits. Translate both endpoints
   before applying the eight-phase construction to the same word. -/
namespace ReturnFocus.D210Bands
open D243 (PhysicalCycle)
variable {a b n w : Nat}

theorem reserve (lo : a+3 ≤ n) : n = 3+(n-3) ∧ a ≤ n-3 :=
  ⟨by omega,by omega⟩

theorem bounded (build : ∀ {m : Nat}, a ≤ m → m < b → PhysicalCycle m w)
    (lo : a+3 ≤ n) (hi : n < b+3) : Target.Realizable n (3+w+21) := by
  obtain ⟨he,hm⟩ := reserve lo
  have hu : n-3 < b := by omega
  rw [he]
  exact D224Final.split_bound (build hm hu)

theorem tail (build : ∀ {m : Nat}, a ≤ m → PhysicalCycle m w)
    (lo : a+3 ≤ n) : Target.Realizable n (3+w+21) := by
  obtain ⟨he,hm⟩ := reserve lo
  rw [he]
  exact D224Final.split_bound (build hm)

#check D243.PhysicalCycle
#check D224Final.split_bound
#check D299.relax
#print axioms D243.PhysicalCycle
#print axioms D224Final.split_bound
#print axioms D299.relax

#check reserve
#check bounded
#check tail
#print axioms reserve
#print axioms bounded
#print axioms tail
end ReturnFocus.D210Bands
