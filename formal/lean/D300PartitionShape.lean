import D300Word
import D300Capacity
import D300Fields

/- Pointwise normal forms for the actual p ≥ 20 word. The gate and frame
   arguments on the right can be held fixed while the other indices vary. -/
namespace ReturnFocus.D300Part
open Locality (Op)
open D300Word
open ShearScan (iOf zOf sOf qOf pathOf)
open GuardScan (Perm applyPerm path)
open Decoder (label predicate)
open SeedIndex (width)
open PaddedLeaf (leafWidth)
open ShearIndex (jobWidth)
variable {p r h : Nat}

theorem label_eq {α : Type} (v : Guard.Frame α) (u : Decoder.Path) :
    label v u = applyPerm v (label GuardScan.identity u) := by
  suffices aux : ∀ w : Perm, label (applyPerm v w) u = applyPerm v (label w u) by
    simpa only [GuardScan.apply_id] using aux GuardScan.identity
  induction u with
  | nil => exact fun _ => rfl
  | cons a u ih =>
    intro w
    rcases a with ⟨b,c⟩
    rw [label,label,← GuardScan.apply_turn]
    exact ih _

def shearGate (hp : 20 ≤ p) (hr : r < 10*3^p) (v : Guard.Frame Carry.Four)
    (i : Nat) (g : ShearIndex.Sh p) (l d z : Nat) : Op :=
  let c := ShearIndex.select (assign hp hr) (ShearIndex.enough r) l g d
  let a := CarryLeaf.Quad.aux _ (ShearIndex.spare (ShearIndex.enough r) d)
  AlignedRoute.lookup p r
    (((Leaf.lower (Leaf.gated Leaf.four v c.f))[i]?).map (CarryLeaf.rename (c.pin a))) z

def patchGate (p r : Nat) (v : Guard.Frame Carry.Four)
    (i : Nat) (u : Fin (L p)) (d z : Nat) : Op :=
  AlignedRoute.lookup p r (localGate p r i (.four u (d,v))) z

def lowerGate (p r : Nat) (v : Guard.Frame Carry.Three)
    (i : Nat) (u : Fin (C p r)) (d z : Nat) : Op :=
  let w := SeedIndex.win (64+r) (L p) u.val u.isLt
  AlignedRoute.lookup p r (localGate p r i (.three w (d,v))) z

def notGate (p r i z : Nat) : Op :=
  AlignedRoute.lookup p r (localGate p r i .lowNOT) z

def perm (h t : Nat) := label GuardScan.identity (path h t)
def pred (h t : Nat) := predicate (path h t)

theorem half_eq (hp : 20 ≤ p) (hr : r < 10*3^p) (h q l t i z : Nat)
    (g : ShearIndex.Sh p) (b : Bool) (hb : g.sign = b) :
    AlignedRoute.lookup p r (ShearIndex.halfAt (assign hp hr) l g q (path h t) i) z =
      match (ShearGate.frames b)[q]? with
      | none => .nop
      | some v => shearGate hp hr (applyPerm v (perm h t)) i g l (pred h t) z := by
  rw [ShearIndex.halfAt,hb]
  cases (ShearGate.frames b)[q]? with
  | none => rfl
  | some v =>
    dsimp only [ShearIndex.pinAt]
    rw [label_eq]
    rfl

/-- A fan needs the sign bit, a cut needs the pulse bit and a back job
    uses neither. In the two open arrays the second pulse is idle. -/
inductive Kind | fan | cut | back deriving DecidableEq

def bit (k : Kind) (p h j y : Nat) : Bool :=
  match k with
  | .fan => BinaryScan.bit j 0
  | .cut => sOf p h y
  | .back => false

def on (k : Kind) (p h y : Nat) : Prop := k = .cut ∨ sOf p h y = false

def action (k : Kind) (b : Bool) (c : Fin (L p+1)) (j : Fin (L p)) : ShearIndex.Sh p :=
  match k with
  | .fan => FanIndex.fanAt false j
  | .cut =>
    let g := (FanIndex.cutJob c j).2
    if b then ShearGate.rev g else g
  | .back => FanIndex.backAt j

def length (k : Kind) (b : Bool) (p c : Nat) : Nat :=
  match k with
  | .cut => c + b.toNat
  | _ => L p + 1

def job (k : Kind) (c : Fin (L p+1)) (j : Fin (L p)) : SeedLower.Job p :=
  match k with
  | .fan => FanIndex.frontJob j
  | .cut => FanIndex.cutJob c j
  | .back => FanIndex.backJob j

theorem sign (k : Kind) (h y : Nat) (c : Fin (L p+1)) (j : Fin (L p)) :
    (action k (bit k p h j.val y) c j).sign = bit k p h j.val y := by
  cases k with
  | fan => simp [action,bit,FanIndex.fanAt]
  | back => rfl
  | cut => cases hb : bit Kind.cut p h j.val y <;> rfl

theorem active (k : Kind) (h y : Nat) (c : Fin (L p+1)) (j : Fin (L p))
    (ho : on k p h y) :
    let b := bit k p h j.val y
    ∀ (a : ShearIndex.Assign p r) q u i,
    ShearIndex.gateAt a (job k c j) (sOf p h y) q u i =
      ShearIndex.halfAt a (length k b p c.val) (action k b c j) q u i := by
  intro b a q u i
  cases k with
  | cut =>
    unfold b bit
    cases hs : sOf p h y <;> rfl
  | fan =>
    have hs : sOf p h y = false := ho.resolve_left (by decide)
    rw [hs]; rfl
  | back =>
    have hs : sOf p h y = false := ho.resolve_left (by decide)
    rw [hs]; rfl

theorem inactive (hp : 20 ≤ p) (hr : r < 10*3^p) (k : Kind) (h y : Nat)
    (c : Fin (L p+1)) (j : Fin (L p)) (ho : ¬ on k p h y) :
    shearAt hp hr h (job k c j) y = .nop := by
  have hs : sOf p h y = true := by
    cases he : sOf p h y with
    | false => exact False.elim (ho (.inr he))
    | true => rfl
  rw [shearAt,hs]
  cases k with
  | cut => exact False.elim (ho (.inl rfl))
  | fan | back => rfl

theorem shear_eq (hp : 20 ≤ p) (hr : r < 10*3^p) (k : Kind) (h y : Nat)
    (c : Fin (L p+1)) (j : Fin (L p)) (ho : on k p h y) :
    let b := bit k p h j.val y
    let t := pathOf p h y
    shearAt hp hr h (job k c j) y =
      match (ShearGate.frames b)[qOf p h y]? with
      | none => .nop
      | some v => shearGate hp hr (applyPerm v (perm h t)) (iOf p y)
        (action k b c j) (length k b p c.val) (pred h t) (zOf p y) := by
  rw [shearAt,active k h y c j ho]
  exact half_eq hp hr _ _ _ _ _ _ _ _ (sign k h y c j)

def index (p h y : Nat) := y / leafWidth p / width h
def route (p h y : Nat) := y / leafWidth p % width h

theorem patch_eq (p r h y : Nat) (hi : index p h y < L p) :
    carryAt p r y (patchAt p r h) =
      patchGate p r (applyPerm Carry.patchFrame (perm h (route p h y)))
        (iOf p y) ⟨_,hi⟩ (pred h (route p h y)) (zOf p y) := by
  unfold index at hi
  rw [carryAt,patchAt,dite_eq_left hi]
  dsimp only [Option.map_some,Option.getD_some]
  rw [label_eq]
  rfl

theorem lower_eq (p r h y : Nat) (hi : index p h y < C p r) :
    carryAt p r y (lowerAt p r h) =
      lowerGate p r (applyPerm Carry.carryFrame (perm h (route p h y)))
        (iOf p y) ⟨C p r-1-index p h y,(desc hi).1⟩ (pred h (route p h y)) (zOf p y) := by
  unfold index at hi
  rw [carryAt,lowerAt,dite_eq_left hi]
  dsimp only [Option.map_some,Option.getD_some]
  rw [label_eq]
  rfl

#check shear_eq
#check patch_eq
#check lower_eq
#print axioms label_eq
#print axioms half_eq
#print axioms sign
#print axioms active
#print axioms inactive
#print axioms shear_eq
#print axioms patch_eq
#print axioms lower_eq
end ReturnFocus.D300Part
