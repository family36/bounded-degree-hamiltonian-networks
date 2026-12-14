import Plain
import ShearScan

namespace ReturnFocus.Regions

def cost := ShearScan.cost (FanIndex.input 25)

theorem jobs : Join.Jobs cost := by
  intro p r h n hp hr hc hn hh
  exact ShearScan.job_test (B:=FanIndex.input 25) hr hc (by omega : 2*h+2*p+25 < n)

theorem all_of_leaves {F : Nat → Nat} (h : Join.Leaves F) :
    Pitch.Readers (Join.budget cost F) :=
  Join.readers jobs h

#print axioms jobs
#print axioms all_of_leaves
end ReturnFocus.Regions
