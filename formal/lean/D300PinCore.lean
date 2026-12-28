import D300PinSpec
import ShearSelect

namespace ReturnFocus.D300Pin
open Formula (Bits)
open Locality (Op)
open D300Cert (Within LocalCover)
open D300Formula (Reads)
open D300Fetch (Arg)
open D300Location (Affine)
open D300Word (L Pins)
open CarryLeaf (Selector)
variable {n p r t k h j c : Nat} {R S P : Bits n → Prop} {f : Bits n → Op}
  {z : Bits n → Nat}

/-- One binary choice charges one bit and one depth level. -/
theorem branch (hs : Reads h R) (hp : Within R j P) (hle : j ≤ h)
    (yes : ∀ {S : Bits n → Prop}, (∀ x, S x → R x) → Reads (h+1) S →
      (∀ x, S x → P x) → LocalCover t k S f)
    (no : ∀ {S : Bits n → Prop}, (∀ x, S x → R x) → Reads (h+1) S →
      (∀ x, S x → ¬ P x) → LocalCover t k S f) :
    LocalCover t (k+1) R f := by
  classical
  rw [Nat.add_comm k 1]
  apply LocalCover.bool (fun x => decide (P x))
  intro b
  cases b with
  | true =>
    have q := yes (S:=fun x => R x ∧ P x) (fun _ u => u.1)
      ((hp.close hs).raise (by omega)) (fun _ u => u.2)
    exact q.domain (by simp)
  | false =>
    have q := no (S:=fun x => R x ∧ ¬ P x) (fun _ u => u.1)
      ((hp.neg.close hs).raise (by omega)) (fun _ u => u.2)
    exact q.domain (by simp)

theorem freeze {β : Type} [DecidablePred P]
    (hs : Reads h R) (hp : Within R j P) (hle : j ≤ h)
    (a b : β)
    (go : ∀ {S : Bits n → Prop}, (∀ x, S x → R x) → Reads (h+1) S →
      ∀ y : β, (∀ x, S x → (if P x then a else b) = y) → LocalCover t k S f) :
    LocalCover t (k+1) R f :=
  branch hs hp hle
    (fun sub rd ok => go sub rd a (fun x hx => ite_eq_left (ok x hx)))
    (fun sub rd ok => go sub rd b (fun x hx => ite_eq_right (ok x hx)))

/-- Pins can use an affine wire ordinal or an affine cell index.
    The last cell already has its exceptional representation here. -/
structure Lines (p r t : Nat) (z : Bits n → Nat) : Prop where
  site : ∀ {S : Bits n → Prop} {i : Bits n → Fin (Route.n p r)},
    Affine S p (fun x => (i x).val) → Arg S (9+4*t) z i
  low : ∀ {S : Bits n → Prop} {i : Bits n → BeforeAfter.Site (L p)},
    Affine S p (fun x => (i x).val) →
    Arg S (9+4*t) z (fun x => ShearGate.low (64+r) (i x))
  high : ∀ {S : Bits n → Prop} {i : Bits n → BeforeAfter.Site (L p)},
    Affine S p (fun x => (i x).val) →
    Arg S (9+4*t) z (fun x => ShearGate.high (64+r) (i x))

def Wire (p r t : Nat) (S : Bits n → Prop) (z a : Bits n → Nat) : Prop :=
  ∀ i : Bits n → Fin (Route.n p r), (∀ x, S x → (i x).val = a x) → Arg S (9+4*t) z i

theorem Lines.wire {a : Bits n → Nat} (e : Lines p r t z) (ha : Affine S p a) :
    Wire p r t S z a :=
  fun _ hi => e.site (ha.congr (fun x hx => (hi x hx).symm))

theorem Lines.const (e : Lines p r t z) (a : Nat) :
    Wire p r t S z (fun _ => a) := e.wire (Affine.const _)

abbrev View := (Carry.Pair → Bool) × Nat × Nat × Nat

def view {m : Nat} {u : Fin c → Fin m} (b : Pins u) : View :=
  (b.sel.f,b.sel.a.val,b.sel.b.val,b.spare.val)

variable {u : Bits n → Fin c → Fin (Route.n p r)}

theorem pins (y : ∀ x, Pins (u x))
    (ht : ∀ i, Arg S (9+4*t) z (fun x => u x i))
    (ha : Arg S (9+4*t) z (fun x => (y x).sel.a))
    (hb : Arg S (9+4*t) z (fun x => (y x).sel.b))
    (hc : Arg S (9+4*t) z (fun x => (y x).spare)) :
    ∀ i, Arg S (9+4*t) z (fun x => (y x).sel.pin (y x).spare i) := by
  intro i
  cases i with
  | none => exact hc
  | some i =>
    cases i using Fin.addCases with
    | left i =>
      simp only [Selector.pin,Selector.pos,Fin.addCases_left]
      exact ht i
    | right i =>
      simp only [Selector.pin,Selector.pos,Fin.addCases_right,Selector.extra]
      by_cases hi : i.val = 0
      · simpa only [hi,ite_true] using ha
      · simpa only [ite_eq_right hi] using hb

theorem table {α : Type} (repr : α → ClockCycle.State c) (v : Guard.Frame α) (i : Nat)
    (y : ∀ x, Pins (u x)) (inj : ∀ x, Function.Injective (u x))
    (hf : Fetch p r t k R z) (sub : ∀ x, S x → R x) (hs : Reads (18+4*t) S)
    (ht : ∀ i, Arg S (9+4*t) z (fun x => u x i))
    (pred : Carry.Pair → Bool) {a b d : Bits n → Nat}
    (ha : Wire p r t S z a) (hb : Wire p r t S z b) (hd : Wire p r t S z d)
    (he : ∀ x, S x → view (y x) = (pred,a x,b x,d x)) :
    LocalCover t k S (fun x => AlignedRoute.lookup p r
      (((Leaf.lower (Leaf.gated repr v (y x).sel.f))[i]?).map
        (CarryLeaf.rename ((y x).sel.pin (y x).spare))) (z x)) := by
  have eq (x) (hx : S x) : (y x).sel.f = pred ∧ (y x).sel.a.val = a x ∧
      (y x).sel.b.val = b x ∧ (y x).spare.val = d x := by
    simpa only [view,Prod.mk.injEq] using he x hx
  let f := fun x => (y x).sel.pin (y x).spare
  let q := (Leaf.lower (Leaf.gated repr v pred))[i]?
  have valid (x) (_ : S x) (g) (hg : g ∈ q.map (CarryLeaf.rename (f x))) : g.Valid := by
    apply CarryLeaf.map_valid (f x) ((y x).sel.pin_inj (inj x) _ (y x).away)
      _ (Leaf.lower_valid (Leaf.gated repr v pred)) g
    exact List.mem_of_getElem? (i:=i) (by rw [List.getElem?_map]; exact hg)
  apply (hf sub hs q f (pins y ht
    (ha _ (fun x hx => (eq x hx).2.1))
    (hb _ (fun x hx => (eq x hx).2.2.1))
    (hd _ (fun x hx => (eq x hx).2.2.2))) valid).congr
  intro x hx
  rw [(eq x hx).1]

#check branch
#check table
#print axioms branch
#print axioms freeze
#print axioms Lines.wire
#print axioms Lines.const
#print axioms pins
#print axioms table
end ReturnFocus.D300Pin
