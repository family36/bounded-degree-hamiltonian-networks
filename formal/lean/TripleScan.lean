import SpareScan

/- Readable selectors for the three-wire lower carry. -/
namespace ReturnFocus.TripleScan
open ClockCycle
open CarryLeaf SeedLeaf
open ScanKit (Cheap Field SmallNat)
open AlignedScan (mix)
open SpareScan (spareCost pinCost)
variable {n N B : Nat} {w : State n → Carry.Window N} {j : State n → Nat}

def base (B : Nat) := B+6
def mid (B : Nat) := base B + mix (base B) B (spareCost (base B))
def total (B : Nat) := mid B + spareCost (mid B)
def cost (B : Nat) := pinCost (total B) + mix (base B) B B

theorem le_cost (B : Nat) : B ≤ cost B := by
  unfold cost mix
  omega

theorem positions (hn : 7 ≤ N) (e : Fin n) (hN : N ≤ 2^n)
    (ht : Field B (fun x => (w x).t)) (hu : Field B (fun x => (w x).upper.val)) :
    ∀ i, Field (base B) (fun x => ((Triple.layout (w x)).target i).val) := by
  have hs : SmallNat (fun x => (w x).t) :=
    fun x => Nat.lt_of_lt_of_le (w x).low.isLt hN
  have h1 : SmallNat (fun _ : State n => 1) := fun _ => by change 1 < 2^n; omega
  have hm := ht.add (Field.const (B:=B) 1) e hs h1
  rw [Nat.max_self] at hm
  intro i
  rcases three_cases i with rfl | rfl | rfl
  · exact ht.raise (Nat.le_add_right _ _)
  · exact hm
  · exact hu.raise (Nat.le_add_right _ _)

theorem triple (hn : 7 ≤ N) (e : Fin n) (hN : N ≤ 2^n)
    (ht : Field B (fun x => (w x).t)) (hu : Field B (fun x => (w x).upper.val))
    (hj : Field B j) (hs : SmallNat j) :
    (∀ q, Field (cost B) (fun x => ((threeSel (w x) hn (j x)).pin
      (dirty hn (threeSel (w x) hn (j x))) q).val)) ∧
    ∀ (v : State n → Guard.Frame Carry.Three),
      (∀ t : Guard.Frame Carry.Three → Bool, Cheap B (fun x => t (v x))) →
      ∀ test : Guard.Frame Carry.Three → (Leaf.Pair → Bool) → Bool,
        Cheap (cost B) (fun x => test (v x) (threeSel (w x) hn (j x)).f) := by
  let t := fun x => (Triple.layout (w x)).target
  let c := fun x => threeSel (w x) hn (j x)
  have hp := positions (w:=w) hn e hN ht hu
  have hq := hj.lt ht e hs (fun x => Nat.lt_of_lt_of_le (w x).low.isLt hN)
  rw [Nat.max_self] at hq
  constructor
  · have hf := SpareScan.first (t:=t) hn e hN (by decide) hp
    have ha : Field (mid B) (fun x => (c x).a.val) := by
      apply ((Field.mux hq hj hf).raise (Nat.le_add_left _ _)).congr
      intro x
      by_cases h : j x < (w x).t <;> simp [c,t,threeSel,h,single,padding]
    have hb : Field (spareCost (mid B)) (fun x => (c x).b.val) := by
      apply (SpareScan.second (t:=t) (a:=fun x => (c x).a) hn e hN (by decide)
        (fun i => (hp i).raise (Nat.le_add_right _ _)) ha).congr
      intro x
      by_cases h : j x < (w x).t <;> simp [c,t,threeSel,h,single,padding]
    have hbt : base B ≤ total B :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    intro q
    have hp' := SpareScan.pin (t:=t) hn e hN (by decide) c
      (fun i => (hp i).raise hbt) (ha.raise (Nat.le_add_right _ _))
      (hb.raise (Nat.le_add_left _ _)) q
    exact hp'.raise (Nat.le_add_right _ _)
  · intro v hv test
    have yes := hv (fun a => test a Prod.fst)
    have no := hv (fun a => test a (fun _ => true))
    apply ((hq.split yes no).raise (Nat.le_add_left _ _)).congr
    intro x
    by_cases h : j x < (w x).t <;> simp [threeSel,h,single,padding]

#print axioms triple
#print axioms le_cost
end ReturnFocus.TripleScan
