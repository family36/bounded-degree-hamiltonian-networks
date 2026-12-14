import SeedLeaf
import PinScan

/-! Reading the first available one of seven pins. At most six target
    positions and, optionally, a first control need to be excluded. -/
namespace ReturnFocus.SpareScan
open ClockCycle
open CarryLeaf SeedLeaf
open ScanKit (Cheap Field SmallNat)
variable {N n k B : Nat} {t : State n → Fin k → Fin N} {a : State n → Fin N}

def stage (B : Nat) := 2*(B+6)+2

theorem equal (e : Fin n) (hN : N ≤ 2^n) (ha : Field B (fun x => (a x).val))
    (z : Fin N) : Cheap (2*(B+6)+1) (fun x => decide (z = a x)) := by
  have he := (Field.const (B:=B) (n:=n) z.val).eq ha e
    (fun _ => Nat.lt_of_lt_of_le z.isLt hN)
    (fun x => Nat.lt_of_lt_of_le (a x).isLt hN)
  rw [Nat.max_self] at he
  exact he.congr (fun x => by simp only [Fin.ext_iff])

theorem blocked (e : Fin n) (hN : N ≤ 2^n)
    (ht : ∀ i, Field B (fun x => (t x i).val)) (l : List (Fin k)) (z : Fin N) :
    Cheap (l.length * stage B) (fun x => decide (z ∈ l.map (t x))) := by
  induction l with
  | nil => simpa using (ScanKit.fix n 0 false)
  | cons i l ih =>
    have he := equal (a:=fun x => t x i) e hN (ht i) z
    rw [List.length_cons,Nat.succ_mul]
    have hm := ih.merge he (· || ·)
    rw [show l.length * stage B + (2*(B+6)+1) + 1 = l.length * stage B + stage B
      by unfold stage; omega] at hm
    exact hm.congr (fun x => by
      by_cases he : z = t x i <;> simp [he])

theorem ofFn_hit (e : Fin n) (hN : N ≤ 2^n)
    (ht : ∀ i, Field B (fun x => (t x i).val)) (z : Fin N) :
    Cheap (k * stage B) (fun x => decide (z ∈ List.ofFn (t x))) := by
  have h := blocked (t:=t) e hN ht (List.finRange k) z
  rw [List.length_finRange] at h
  exact h.congr (fun x => by rw [List.finRange,List.map_ofFn];rfl)

def spareCost (B : Nat) := 7*(2*(7 * stage B)+3)

theorem search {b : State n → List (Fin N)}
    (hb : ∀ z, Cheap (7 * stage B) (fun x => decide (z ∈ b x)))
    (d : Fin N) (l : List (Fin N)) :
    Field (l.length * (2*(7 * stage B)+3)) (fun x => (unused (b x) d l).val) := by
  induction l with
  | nil => exact Field.const d.val
  | cons z l ih =>
    have h := Field.mux (hb z) ih (Field.const (B:=0) z.val)
    rw [List.length_cons,Nat.succ_mul]
    apply (h.raise (by omega)).congr
    intro x
    by_cases he : z ∈ b x <;> simp [unused,he]

theorem search_seven (hn : 7 ≤ N) {b : State n → List (Fin N)}
    (hb : ∀ z, Cheap (7 * stage B) (fun x => decide (z ∈ b x))) :
    Field (spareCost B) (fun x => (spare hn (b x)).val) := by
  have h := search (b:=b) hb ⟨0,by omega⟩ (seven hn)
  rw [show (seven hn).length = 7 by rw [seven,List.length_map,List.length_finRange]] at h
  exact h

theorem first (hn : 7 ≤ N) (e : Fin n) (hN : N ≤ 2^n) (hk : k ≤ 6)
    (ht : ∀ i, Field B (fun x => (t x i).val)) :
    Field (spareCost B) (fun x => (spare hn (List.ofFn (t x))).val) := by
  apply search_seven
  intro z
  exact (ofFn_hit (t:=t) e hN ht z).raise (Nat.mul_le_mul_right _ (by omega))

theorem second (hn : 7 ≤ N) (e : Fin n) (hN : N ≤ 2^n) (hk : k ≤ 6)
    (ht : ∀ i, Field B (fun x => (t x i).val))
    (ha : Field B (fun x => (a x).val)) :
    Field (spareCost B) (fun x => (spare hn (a x :: List.ofFn (t x))).val) := by
  apply search_seven
  intro z
  have hd := (equal (a:=a) e hN ha z).merge (ofFn_hit (t:=t) e hN ht z) (· || ·)
  have hu := Nat.mul_le_mul_right (stage B) hk
  apply (hd.raise (by unfold stage at *; omega)).congr
  intro x
  by_cases he : z = a x <;> simp [he]

def pinCost (B : Nat) := B + spareCost B

theorem pin (hn : 7 ≤ N) (e : Fin n) (hN : N ≤ 2^n) (hk : k ≤ 4)
    (c : ∀ x, Selector (t x))
    (ht : ∀ i, Field B (fun x => (t x i).val))
    (ha : Field B (fun x => (c x).a.val)) (hb : Field B (fun x => (c x).b.val))
    (q : Leaf.Wire (k+2)) :
    Field (pinCost B) (fun x => ((c x).pin (dirty hn (c x)) q).val) := by
  have pos (i : Fin (k+2)) : Field B (fun x => ((c x).pos i).val) := by
    cases i using Fin.addCases with
    | left i => simpa only [Selector.pos,Fin.addCases_left] using ht i
    | right i =>
      by_cases he : i.val = 0
      · simpa only [Selector.pos,Fin.addCases_right,Selector.extra,he,ite_true] using ha
      · simpa only [Selector.pos,Fin.addCases_right,Selector.extra,he,ite_false] using hb
  cases q with
  | none =>
    exact (first (t:=fun x => (c x).pos) hn e hN (by omega) pos).raise (Nat.le_add_left _ _)
  | some i => exact (pos i).raise (Nat.le_add_right _ _)

#print axioms first
#print axioms second
#print axioms pin
end ReturnFocus.SpareScan
