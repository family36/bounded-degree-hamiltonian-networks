import Std

/- Round the accumulated scan exponent once. The second term retains
   room for two long fields when the mask bound uses T ≤ t + 6. -/
namespace ReturnFocus.U11Formula

def g (t : Nat) : Nat := max ((5*t+1)/2) (2*t+6)

theorem scan_le (t : Nat) : 5*t ≤ 2*g t := by
  unfold g
  omega

theorem two_le (t : Nat) : 2*t+6 ≤ g t :=
  Nat.le_max_right _ _

theorem g_mono {t u : Nat} (h : t ≤ u) : g t ≤ g u := by
  unfold g
  omega

theorem g_top : g 10 = 26 := by decide

#check g
#print axioms g

#check scan_le
#check two_le
#check g_mono
#check g_top
#print axioms scan_le
#print axioms two_le
#print axioms g_mono
#print axioms g_top
end ReturnFocus.U11Formula
