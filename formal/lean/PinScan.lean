import AlignedScan
import PinnedLeaf

/-! Fixed-size pin relabelling and bounded lookup. The control table and
    its placement are read independently, not jointly as a large address. -/
namespace ReturnFocus.PinScan
open ClockCycle
open ScanKit (Cheap Field)
open AlignedScan (Readable Tag)
variable {p r n B k : Nat} {α : Type}

abbrev Local (k : Nat) := Option (Borrow.Gate (Leaf.Wire k))

def tag : Local k → Tag
  | none => .none
  | some (.neg _) => .neg
  | some (.cx _ _) => .cx
  | some (.ccx _ _ _) => .ccx

def which (q : Fin 3) : Local k → Option (Leaf.Wire k)
  | none => none
  | some (.neg i) => if q = 0 then some i else none
  | some (.cx a i) => if q = 0 then some i else if q = 1 then some a else none
  | some (.ccx a b i) => if q = 0 then some i else if q = 1 then some a else some b

def enc : Option (Leaf.Wire k) → Fin (k+2)
  | none => 0
  | some none => 1
  | some (some i) => i.succ.succ

def ptr (pin : Leaf.Wire k → Fin (Route.n p r)) (j : Fin (k+2)) : Nat :=
  Fin.cases 0 (Fin.cases (pin none).val (fun i => (pin (some i)).val)) j

theorem tag_name (pin : Leaf.Wire k → Fin (Route.n p r)) (w : Local k) :
    AlignedScan.tag (w.map (CarryLeaf.rename pin)) = tag w := by
  cases w with
  | none => rfl
  | some g => cases g <;> rfl

theorem wire_name (pin : Leaf.Wire k → Fin (Route.n p r)) (q : Fin 3) (w : Local k) :
    AlignedScan.wire q (w.map (CarryLeaf.rename pin)) = ptr pin (enc (which q w)) := by
  have hw (i : Leaf.Wire k) : ptr pin (enc (some i)) = (pin i).val := by
    cases i <;> rfl
  cases w with
  | none => rfl
  | some g =>
    cases g <;> simp only [Option.map_some,CarryLeaf.rename,AlignedScan.wire,which]
    all_goals split <;> first | rfl | exact (hw _).symm | (split <;> first | rfl | exact (hw _).symm)

def cost (B : Nat) := AlignedScan.pickCost 8 B

theorem readable (w : State n → Local k) (pin : State n → Leaf.Wire k → Fin (Route.n p r))
    (hw : ∀ f : Local k → Bool, Cheap B (fun x => f (w x)))
    (hp : ∀ i, Field B (fun x => (pin x i).val)) (hk : k ≤ 6) :
    Readable (cost B) (fun x => (w x).map (CarryLeaf.rename (pin x))) := by
  apply AlignedScan.Readable.raise (B:=AlignedScan.pickCost (k+2) B) _
  · unfold cost AlignedScan.pickCost
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : k+2 ≤ 8)) _
  refine AlignedScan.pointers _ (fun i x => ptr (pin x) i)
    (fun q x => enc (which q (w x))) ?_ ?_ ?_ ?_
  · intro f
    exact (hw (fun g => f (tag g))).congr (fun x => by rw [tag_name])
  · exact fun q i => hw (fun g => decide (enc (which q g) = i))
  · intro i
    cases i using Fin.cases with
    | zero => exact Field.const 0
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hp none
      | succ i => exact hp (some i)
  · exact fun q x => wire_name (pin x) q (w x)

#print axioms readable

/-- Cost of evaluating a bounded local address over previously readable data. -/
def tableCost (B : Nat) : Nat → Nat
  | 0 => B
  | d+1 => ((B + tableCost B d + 1) + (B + tableCost B d + 1) + 1)

theorem table {X : Type} (w : State n → X)
    (hw : ∀ t : X → Bool, Cheap B (fun x => t (w x)))
    (d : Nat) (i : State n → Nat) (hi : Field B i) (hs : ∀ x, i x < 2^d)
    (test : X → Nat → Bool) :
    Cheap (tableCost B d) (fun x => test (w x) (i x)) := by
  induction d generalizing i test with
  | zero =>
    exact (hw (fun a => test a 0)).congr (fun x => by
      have h := hs x
      rw [Nat.pow_zero] at h
      rw [show i x = 0 by omega])
  | succ d ih =>
    have b : ∀ x, i x / 2^1 < 2^d := by
      intro x
      rw [Nat.pow_one,Nat.div_lt_iff_lt_mul (by decide),← Nat.pow_succ]
      exact hs x
    have e := ih _ (hi.shift 1) b (fun a j => test a (2*j))
    have u := ih _ (hi.shift 1) b (fun a j => test a (2*j+1))
    rw [tableCost]
    apply ((hi 0).split u e).congr
    intro x
    simp only [BinaryScan.bit,Nat.pow_zero,Nat.div_one,Nat.pow_one,beq_iff_eq]
    split <;> congr 1 <;> omega

def localCost (B : Nat) := tableCost B 12

theorem localRead (repr : α → Leaf.Bits k) (v : State n → Guard.Frame α)
    (f : State n → Leaf.Pair → Bool) (i : State n → Nat)
    (hvf : ∀ t : Guard.Frame α → (Leaf.Pair → Bool) → Bool,
      Cheap B (fun x => t (v x) (f x)))
    (hi : Field B i) (hi' : ∀ x, i x < 2^12) (test : Local (k+2) → Bool) :
    Cheap (localCost B)
      (fun x => test ((Leaf.lower (Leaf.gated repr (v x) (f x)))[i x]?)) :=
  table (fun x => (v x,f x)) (fun t => hvf (fun a b => t (a,b))) 12 i hi hi'
    (fun a j => test ((Leaf.lower (Leaf.gated repr a.1 a.2))[j]?))

#print axioms table
#print axioms localRead
end ReturnFocus.PinScan
