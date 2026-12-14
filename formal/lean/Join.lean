import Target
import FanIndex
import WordScan

/- Only two local table lookups are needed. Neither lookup is an
   arbitrary oracle: both must be established by finite scan programs. -/
namespace ReturnFocus.Join
open ClockCycle
open ReturnFocus Pitch ScanKit Locality

def Jobs (C : Nat) :=
  ∀ p r h n, 165 ≤ p → ∀ (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)),
    32*p ≤ n → h ≤ 2*p+5 →
    FanIndex.Given n (FanIndex.input 25) C (jobs hr hc h)

def Leaves (F : Nat → Nat) :=
  ∀ p r n, 165 ≤ p → r < 10*3^p → 10*3^p < 16*(2*3^p/3-64) →
    32*p ≤ n →
    WordScan.VReadable p r n (WordScan.leafCost 25) (F (WordScan.leafCost 25))

def budget (C : Nat) (F : Nat → Nat) :=
  max (FanIndex.cost 25 C) (WordScan.cost F 25)

theorem readers {C : Nat} {F : Nat → Nat} (hj : Jobs C) (hv : Leaves F) :
    Pitch.Readers (budget C F) := by
  intro p r h n hp hr hc hn _ _ hh
  have hp' : 1 ≤ p := by omega
  have h1 := hj p r h n hp hr hc hn hh
  have h2 : WordScan.VReadable p r n (WordScan.leafCost 25) (F (WordScan.leafCost 25)) := hv p r n hp hr hc hn
  have h3 : FanIndex.cost 25 C ≤ budget C F := Nat.le_max_left _ _
  have h4 : WordScan.cost F 25 ≤ budget C F := Nat.le_max_right _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx hs t
    exact (FanIndex.front hp' hn h1 hx hs t).raise h3
  · intro x hx hs t
    exact (FanIndex.cut hp' hr hn h1 hx hs t).raise h3
  · intro x hx hs t
    exact (WordScan.slot_test (F:=F) hp hr hn hh x hx hs h2 t).raise h4
  · intro x hx hs t
    exact (FanIndex.back hp' hn h1 hx hs t).raise h3

theorem implication {C : Nat} {F : Nat → Nat} (hj : Jobs C) (hv : Leaves F) :
    Target.Bounded ∧ ¬Target.Weak :=
  Target.consequences (readers hj hv)

#print axioms readers
#check implication
#print axioms implication
end ReturnFocus.Join
