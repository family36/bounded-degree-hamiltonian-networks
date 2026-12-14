import SpareScan

/-!
Read all pin indices and the predicate of a four-wire carry leaf from
the row number and guard-tree predicate number. The borrowed pins are
exactly those in SeedLeaf.fourSel; no new convention for padding.
-/
namespace ReturnFocus.QuadScan
open ClockCycle
open CarryLeaf SeedLeaf
open ScanKit (Cheap Field SmallNat)
open SpareScan (spareCost pinCost)
open AlignedScan (mix)
variable {k m n B : Nat} {i : State n → Fin m} {j : State n → Nat}

def valid (k : Nat) (i : Fin m) (j : Nat) :=
  decide (j < k+m) && !(decide (j = k+i.val))

def direct (k j : Nat) := decide (j < k)
def other (k : Nat) (i : Fin m) (j : Nat) := valid k i j && !direct k j
def earlier (k : Nat) (i : Fin m) (j : Nat) := decide (j < k+i.val)

def useFn (k : Nat) (i : Fin m) (j : Nat) : Leaf.Pair → Bool :=
  if direct k j then Prod.fst else if valid k i j then
    (if earlier k i j then Carry.three else Carry.nonzero) else fun _ => true

def Info (hn : 7 ≤ Carry.size k m) (i : Fin m) (j : Nat) (c : Selector (Quad.pos k i)) :=
  (c.a.val = if valid k i j then j else (spare hn (List.ofFn (Quad.pos k i))).val) ∧
  (c.b.val = if other k i j then m+j else (spare hn (c.a :: List.ofFn (Quad.pos k i))).val) ∧
  c.f = useFn k i j

theorem test_info (hn : 7 ≤ Carry.size k m) (i : Fin m) (j : Fin (k+m)) :
    Info hn i j.val (fourTest k i hn j) := by
  cases j using Fin.addCases with
  | left u =>
    have hu : u.val < k+m := by omega
    have hne : u.val ≠ k+i.val := by omega
    simp [Info,fourTest,Fin.addCases_left,single,Quad.aux,useFn,other,valid,direct,
      hu,hne,u.isLt]
  | right u =>
    have hu : k+u.val < k+m := by omega
    have hk : ¬k+u.val < k := by omega
    by_cases he : u = i
    · subst u
      simp [Info,fourTest,Fin.addCases_right,padding,single,useFn,other,valid,direct,hk]
    · have hne : u.val ≠ i.val := fun h => he (Fin.ext h)
      simp only [Info,fourTest,Fin.addCases_right,he,↓reduceDIte,
        Quad.lo,Quad.hi,Fin.val_castSucc,Fin.val_natAdd,Fin.val_castAdd]
      simp [other,valid,direct,useFn,hu,hne,earlier]
      constructor
      · omega
      · funext v
        simp [Carry.test]
        split <;> rfl

theorem info (hn : 7 ≤ Carry.size k m) (i : Fin m) (j : Nat) :
    Info hn i j (fourSel k i hn j) := by
  rw [fourSel]
  split
  next h => exact test_info hn i ⟨j,h⟩
  next h =>
    have hk : ¬j < k := by omega
    simp [Info,padding,single,useFn,valid,direct,other,h,hk]

def condCost (B : Nat) := 8*B+64
def aCost (B : Nat) := mix (condCost B) B (spareCost (B+6))
def bCost (B : Nat) := mix (condCost B) (B+6) (spareCost (B+6+aCost B))
def common (B : Nat) := B+6+aCost B+bCost B
def fCost (B : Nat) :=
  let c := condCost B
  mix c B (mix c (mix c B B) B)
def cost (B : Nat) := pinCost (common B) + fCost B

theorem le_cost (B : Nat) : B ≤ cost B := by
  unfold cost SpareScan.pinCost common
  omega

theorem positions (e : Fin n) (hN : Carry.size k m ≤ 2^n)
    (hi : Field B (fun x => (i x).val)) :
    ∀ q, Field (B+6) (fun x => (Quad.pos k (i x) q).val) := by
  have hi' : SmallNat (fun x => (i x).val) := by
    intro x
    have := (i x).isLt
    unfold Carry.size Carry.rest at hN
    dsimp
    omega
  have base (a : Nat) (ha : a ≤ k+m) :=
    (Field.const (B:=B) a).add hi e (fun _ => by change a < 2^n; unfold Carry.size Carry.rest at hN; omega) hi'
  intro q
  unfold Quad.pos
  by_cases hz : q.val = 0
  · have h := base k (by omega)
    rw [Nat.max_self] at h
    simp only [hz,↓reduceIte]
    exact h
  simp only [hz,↓reduceIte]
  by_cases ho : q.val = 1
  · have h := base (k+m) (Nat.le_refl _)
    rw [Nat.max_self] at h
    simp only [ho,↓reduceIte]
    exact h.congr (fun x => Nat.add_assoc _ _ _)
  simp only [ho,↓reduceIte]
  by_cases ht : q.val = 2
  · simp only [ht,↓reduceIte]; exact Field.const _
  · simp only [ht,↓reduceIte]; exact Field.const _

theorem conditions (e : Fin n) (hN : Carry.size k m ≤ 2^n)
    (hi : Field B (fun x => (i x).val)) (hj : Field B j) (hs : SmallNat j) :
    Cheap (condCost B) (fun x => valid k (i x) (j x)) ∧
    Cheap (condCost B) (fun x => direct k (j x)) ∧
    Cheap (condCost B) (fun x => other k (i x) (j x)) ∧
    Cheap (condCost B) (fun x => earlier k (i x) (j x)) := by
  unfold Carry.size Carry.rest at hN
  have low := hj.lt (Field.const (B:=B) (k+m)) e hs (fun _ => by omega)
  have dir := hj.lt (Field.const (B:=B) k) e hs (fun _ => by omega)
  have ad := (Field.const (B:=B) k).add hi e (fun _ => by change k < 2^n; omega)
    (fun x => by have := (i x).isLt; change (i x).val < 2^n; omega)
  have ac : SmallNat (fun x => k+(i x).val) := by
    intro x
    have := (i x).isLt
    dsimp
    omega
  have eq := hj.eq ad e hs ac
  have early := hj.lt ad e hs ac
  have ok := low.merge eq.neg (· && ·)
  have rest := ok.merge dir.neg (· && ·)
  exact ⟨ok.raise (by unfold condCost; omega),dir.raise (by unfold condCost; omega),
    rest.raise (by unfold condCost; omega),early.raise (by unfold condCost; omega)⟩

theorem pins (hn : 7 ≤ Carry.size k m) (e : Fin n) (hN : Carry.size k m ≤ 2^n)
    (hi : Field B (fun x => (i x).val)) (hj : Field B j) (hs : SmallNat j) :
    ∀ q, Field (cost B) (fun x =>
      ((fourSel k (i x) hn (j x)).pin (dirty hn (fourSel k (i x) hn (j x))) q).val) := by
  let t := fun x => Quad.pos k (i x)
  let c := fun x => fourSel k (i x) hn (j x)
  have ht := positions e hN hi
  obtain ⟨hv,_,ho,_⟩ := conditions e hN hi hj hs
  have first := SpareScan.first (t:=t) hn e hN (by decide) ht
  have ha : Field (aCost B) (fun x => (c x).a.val) :=
    (Field.mux hv hj first).congr (fun x => (info hn (i x) (j x)).1.symm)
  have ht' (q) := (ht q).raise (show B+6 ≤ B+6+aCost B from Nat.le_add_right _ _)
  have ha' := ha.raise (show aCost B ≤ B+6+aCost B from Nat.le_add_left _ _)
  have second := SpareScan.second (t:=t) (a:=fun x => (c x).a) hn e hN (by decide) ht' ha'
  have add := (Field.const (B:=B) m).add hj e
    (fun _ => by change m < 2^n; unfold Carry.size Carry.rest at hN; omega) hs
  rw [Nat.max_self] at add
  have hb : Field (bCost B) (fun x => (c x).b.val) :=
    (Field.mux ho add second).congr (fun x => (info hn (i x) (j x)).2.1.symm)
  intro q
  have hpin := SpareScan.pin (t:=t) (B:=common B) hn e hN (by decide) c
    (fun i => (ht i).raise (by unfold common; omega))
    (ha.raise (by unfold common; omega)) (hb.raise (by unfold common; omega)) q
  exact hpin.raise (Nat.le_add_right _ _)

theorem fn (hn : 7 ≤ Carry.size k m) (e : Fin n) (hN : Carry.size k m ≤ 2^n)
    (hi : Field B (fun x => (i x).val)) (hj : Field B j) (hs : SmallNat j)
    (v : State n → Guard.Frame Carry.Four)
    (hv : ∀ t : Guard.Frame Carry.Four → Bool, Cheap B (fun x => t (v x)))
    (test : Guard.Frame Carry.Four → (Leaf.Pair → Bool) → Bool) :
    Cheap (cost B) (fun x => test (v x) (fourSel k (i x) hn (j x)).f) := by
  obtain ⟨hvalid,hdir,_,he⟩ := conditions e hN hi hj hs
  have c (f : Leaf.Pair → Bool) := hv (fun v => test v f)
  have hf := hdir.split (c Prod.fst)
    (hvalid.split (he.split (c Carry.three) (c Carry.nonzero)) (c (fun _ => true)))
  apply (hf.raise (show fCost B ≤ cost B from Nat.le_add_left _ _)).congr
  intro x
  rw [(info hn (i x) (j x)).2.2, useFn]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem quad (hn : 7 ≤ Carry.size k m) (e : Fin n) (hN : Carry.size k m ≤ 2^n)
    (hi : Field B (fun x => (i x).val)) (hj : Field B j) (hs : SmallNat j) :
    (∀ q, Field (cost B) (fun x =>
      ((fourSel k (i x) hn (j x)).pin (dirty hn (fourSel k (i x) hn (j x))) q).val)) ∧
    ∀ v : State n → Guard.Frame Carry.Four,
      (∀ t : Guard.Frame Carry.Four → Bool, Cheap B (fun x => t (v x))) →
      ∀ test : Guard.Frame Carry.Four → (Leaf.Pair → Bool) → Bool,
        Cheap (cost B) (fun x => test (v x) (fourSel k (i x) hn (j x)).f) :=
  ⟨pins hn e hN hi hj hs,fn hn e hN hi hj hs⟩

#print axioms test_info
#print axioms info
#print axioms le_cost
#print axioms positions
#print axioms conditions
#print axioms pins
#print axioms fn
#print axioms quad

end ReturnFocus.QuadScan
