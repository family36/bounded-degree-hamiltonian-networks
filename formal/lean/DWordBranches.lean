/- Bound on the concatenation before filtering idle names. -/
namespace ReturnFocus.DWordCap

def B : Nat := 3 * 2^(6+22+12) + 2 * 2^(22+12) + 2^(12+12)

/-- The six terms follow the order fan, cut, patch, lower, neg, back. -/
theorem sectors :
    2^40 + 2^40 + 2^34 + 2^34 + 2^24 + 2^40 = B := by
  unfold B
  decide

#check B
#print axioms B
#check sectors
#print axioms sectors
end ReturnFocus.DWordCap
