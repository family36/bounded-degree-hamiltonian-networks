import GuardScan
import AlignedScan
import SeedV

/-! Total, fixed-arity observations of a carry leaf. We use lowNOT as
    the default leaf outside the carry word. A separate hit test makes
    the final physical read default to nop (not to lowNOT). -/

namespace ReturnFocus.WordScan
open ClockCycle
open Carry (Leaf Four Three carryFrame patchFrame)
open ScanKit (Cheap Field SmallNat)
open AlignedScan (Visible mix)
open Locality (Op)
open SeedIndex (word core width)
open SeedLower (Task)
open PaddedLeaf (leafWidth)

variable {n B C k m p r h : Nat}

inductive Tag
  | four | three | lowNOT
  deriving DecidableEq

def tag : Leaf k m → Tag
  | .four _ _ => .four
  | .three _ _ => .three
  | .lowNOT => .lowNOT

def i₄ : Leaf k m → Nat
  | .four i _ => i.val
  | _ => 0

def i₃ : Leaf k m → Nat
  | .three w _ => w.t
  | _ => 0

def upper : Leaf k m → Nat
  | .three w _ => w.upper.val
  | _ => 0

def pred : Leaf k m → Nat
  | .four _ l => l.1
  | .three _ l => l.1
  | .lowNOT => 0

def frame₃ : Leaf k m → Guard.Frame Three
  | .three _ l => l.2
  | _ => carryFrame

def frame₄ : Leaf k m → Guard.Frame Four
  | .four _ l => l.2
  | _ => patchFrame

structure ReadableLeaf (B : Nat) (l : State n → Leaf k m) : Prop where
  tag : ∀ test : Tag → Bool, Cheap B (fun z => test (WordScan.tag (l z)))
  i₄ : Field B (fun z => WordScan.i₄ (l z))
  i₃ : Field B (fun z => WordScan.i₃ (l z))
  upper : Field B (fun z => WordScan.upper (l z))
  pred : Field B (fun z => WordScan.pred (l z))
  small : SmallNat (fun z => WordScan.pred (l z))
  frame₃ : ∀ test : Guard.Frame Three → Bool, Cheap B (fun z => test (WordScan.frame₃ (l z)))
  frame₄ : ∀ test : Guard.Frame Four → Bool, Cheap B (fun z => test (WordScan.frame₄ (l z)))

/-! First remove dependent bounds from the two indexed constructors.
    A record of observations also lets us share the branch proof. -/

structure View where
  tag : Tag
  i₄ : Nat
  i₃ : Nat
  upper : Nat
  pred : Nat
  frame₃ : Guard.Frame Three
  frame₄ : Guard.Frame Four

def view (l : Leaf k m) : View :=
  ⟨tag l, i₄ l, i₃ l, upper l, pred l, frame₃ l, frame₄ l⟩

def root (h a : Nat) := a / 2^(2*h)
def count (k m : Nat) := m + core k m
def down (k m h a : Nat) := count k m - 1 - root h a

def rise (h a : Nat) : View :=
  ⟨.four,root h a,0,0,Decoder.predicate (GuardScan.path h a),carryFrame,
   Decoder.label patchFrame (GuardScan.path h a)⟩

def fall (k m h a : Nat) : View :=
  ⟨.three,0,down k m h a,down k m h a+2,Decoder.predicate (GuardScan.path h a),
   Decoder.label carryFrame (GuardScan.path h a),patchFrame⟩

def stop : View := ⟨.lowNOT,0,0,0,0,carryFrame,patchFrame⟩

def leaf (k m h a : Nat) : Leaf k m := ((word k m h)[a]?).getD .lowNOT

theorem decomp (h a : Nat) :
    root h a * width h + Decoder.ordinal (GuardScan.path h a) = a := by
  rw [root,SeedIndex.width_two,GuardScan.ordinal_eq,Nat.mul_comm,Nat.div_add_mod]

theorem word_four (k : Nat) {a : Nat} (ha : root h a < m) :
    (word k m h)[a]? = some (.four ⟨root h a,ha⟩
      (Decoder.predicate (GuardScan.path h a),Decoder.label patchFrame (GuardScan.path h a))) := by
  have he := SeedIndex.word_four k ⟨root h a,ha⟩ (GuardScan.path h a)
  rw [GuardScan.path_length] at he
  simpa only [decomp] using he

theorem down_ok {a : Nat} (ha : ¬root h a < m) (hb : root h a < count k m) :
    down k m h a + 1 ≤ core k m := by unfold down count at *; omega

theorem word_three {a : Nat} (ha : ¬root h a < m) (hb : root h a < count k m) :
    (word k m h)[a]? = some (.three (SeedIndex.win k m _ (down_ok ha hb))
      (Decoder.predicate (GuardScan.path h a),Decoder.label carryFrame (GuardScan.path h a))) := by
  have he := SeedIndex.word_three (j:=root h a-m) (down_ok ha hb)
    (by unfold down count at *; omega) (GuardScan.path h a)
  rw [GuardScan.path_length,Nat.add_sub_of_le (Nat.le_of_not_gt ha),decomp] at he
  exact he

theorem tail {a : Nat} (hb : ¬root h a < count k m) :
    leaf k m h a = .lowNOT := by
  have hd := Nat.mul_le_mul_right (width h) (Nat.le_of_not_gt hb)
  have he := decomp h a
  unfold count at hd
  unfold leaf
  by_cases ht : a = (m + core k m) * width h
  · rw [ht,SeedIndex.word_last]; rfl
  · rw [List.getElem?_eq_none (by rw [SeedIndex.word_length]; omega)]; rfl

theorem view_eq (k m h a : Nat) :
    view (leaf k m h a) =
      if root h a < m then rise h a
      else if root h a < count k m then fall k m h a else stop := by
  split
  next ha => rw [leaf,word_four k ha]; rfl
  next ha =>
    split
    next hb => rw [leaf,word_three ha hb]; rfl
    next hb => rw [tail hb]; rfl

/-! Convert the bit and permutation scans into the common cost model. -/

variable {u x : State n → Nat}

theorem label_cheap {α : Type} (f : Guard.Frame α) (P : Guard.Frame α → Bool)
    (hh : h ≤ n) (hu : Field B u) :
    Cheap (B+18) (fun z => P (Decoder.label f (GuardScan.path h (u z)))) := by
  have ht := GuardScan.label_test f P (hu.bits (2*h))
  apply ht.monotone (by omega)
  have hb := Nat.mul_le_mul (show h ≤ n+2 by omega) (ScanKit.plus_two n B)
  rw [← Nat.pow_succ'] at hb
  exact Nat.le_trans hb (Nat.pow_le_pow_right (by omega) (by omega))

theorem pred_field (h : Nat) (hu : Field B u) :
    Field B (fun z => Decoder.predicate (GuardScan.path h (u z))) :=
  fun j => GuardScan.predicate_all (hu.bits (2*h)) j

theorem pred_small (k m : Nat) (hh : h ≤ n) (u : State n → Nat) :
    SmallNat (fun z => pred (leaf k m h (u z))) := by
  intro z
  change (view (leaf k m h (u z))).pred < 2^n
  have hb := Nat.lt_of_lt_of_le (GuardScan.pred_fits h u z)
    (Nat.pow_le_pow_right (by decide) hh)
  rw [view_eq]
  split
  · exact hb
  · split
    · exact hb
    · exact Nat.two_pow_pos _

theorem down_field (e : Fin n) (h : Nat) (hc : count k m < 2^n)
    (hu : Field B u) (hs : SmallNat u) :
    Field (B+6) (fun z => down k m h (u z)) := by
  have ht := (Field.const (n:=n) (B:=B) (count k m-1)).sub (hu.shift (2*h)) e
    (fun _ => by dsimp only; omega) (hs.shift (2*h))
  simpa only [Nat.max_self,down,root] using ht

theorem upper_field (e : Fin n) (h : Nat) (hc : count k m < 2^n) (h2 : 2 < 2^n)
    (hu : Field B u) (hs : SmallNat u) :
    Field (B+12) (fun z => down k m h (u z) + 2) := by
  have ht := (down_field e h hc hu hs).add (Field.const (B:=B+6) 2) e
    (fun z => by dsimp only [down]; omega) (fun _ => h2)
  simpa only [Nat.max_self] using ht

def leafCost (B : Nat) := mix (B+6) (B+18) (mix (B+6) (B+18) (B+18))

theorem observe (e : Fin n) (hc : count k m < 2^n)
    (hu : Field B u) (hs : SmallNat u) (P : View → Bool)
    (hf : Cheap (B+18) (fun z => P (rise h (u z))))
    (hg : Cheap (B+18) (fun z => P (fall k m h (u z)))) :
    Cheap (leafCost B) (fun z => P (view (leaf k m h (u z)))) := by
  have ht := AlignedScan.smaller e (hu.shift (2*h)) (Field.const m) (hs.shift (2*h))
    (fun _ => by unfold count at hc; omega)
  have hw := AlignedScan.smaller e (hu.shift (2*h)) (Field.const (count k m))
    (hs.shift (2*h)) (fun _ => hc)
  apply (ht.split hf (hw.split hg (ScanKit.fix n (B+18) (P stop)))).congr
  intro z
  rw [view_eq]
  simp only [root,decide_eq_true_eq]
  split <;> simp_all only [↓reduceIte]
  split <;> simp_all only [↓reduceIte]

theorem readable (e : Fin n) (hh : h ≤ n) (hc : count k m < 2^n) (h2 : 2 < 2^n)
    (hu : Field B u) (hs : SmallNat u) :
    ReadableLeaf (leafCost B) (fun z => leaf k m h (u z)) := by
  have ho := observe (h:=h) e hc hu hs
  have hz := ScanKit.fix n (B+18)
  have hp := (pred_field h hu).raise (show B ≤ B+18 by omega)
  have hf := (hu.shift (2*h)).raise (show B ≤ B+18 by omega)
  have hg := (down_field e h hc hu hs).raise (show B+6 ≤ B+18 by omega)
  have ht := (upper_field e h hc h2 hu hs).raise (show B+12 ≤ B+18 by omega)
  exact {
    tag := fun test => ho (fun v => test v.tag) (hz (test .four)) (hz (test .three))
    i₄ := fun j => ho (fun v => BinaryScan.bit v.i₄ j) (hf j) (hz (BinaryScan.bit 0 j))
    i₃ := fun j => ho (fun v => BinaryScan.bit v.i₃ j) (hz (BinaryScan.bit 0 j)) (hg j)
    upper := fun j => ho (fun v => BinaryScan.bit v.upper j) (hz (BinaryScan.bit 0 j)) (ht j)
    pred := fun j => ho (fun v => BinaryScan.bit v.pred j) (hp j) (hp j)
    small := pred_small _ _ hh _
    frame₃ := fun test => ho (fun v => test v.frame₃) (hz (test carryFrame)) (label_cheap _ test hh hu)
    frame₄ := fun test => ho (fun v => test v.frame₄) (label_cheap _ test hh hu) (hz (test patchFrame))
  }

/-! A single interface to the leaf renderer. The bound H need only
    work for the one input cost D actually encountered here. -/

def VReadable (p r n D H : Nat) :=
  ∀ {l : State n → Task p r}, ReadableLeaf D l →
  ∀ {x : State n → Nat}, Field D x → SmallNat x → (∀ z, x z < leafWidth p) →
    Visible H (fun z => ((SeedV.v p r (l z))[x z]?).getD Op.nop)

theorem slot_eq (k m h a U : Nat) (v : Leaf k m → List Op) :
    (SeedIndex.slot U (word k m h) v a).getD Op.nop =
      if a / U < (word k m h).length then
        ((v (leaf k m h (a/U)))[a%U]?).getD Op.nop
      else Op.nop := by
  unfold SeedIndex.slot leaf
  split
  next ha => rw [List.getElem?_eq_getElem ha]; rfl
  next ha => rw [List.getElem?_eq_none (Nat.le_of_not_gt ha)]; rfl

/-- A fixed breakpoint need not fit into n bits: in that case all
    possible inputs are in the lower branch. -/
theorem before (e : Fin n) (a : Nat) (hu : Field B u) (hs : SmallNat u) :
    Cheap (B+6) (fun z => decide (u z < a)) := by
  by_cases ha : a < 2^n
  · exact AlignedScan.smaller e hu (Field.const a) hs (fun _ => ha)
  · apply (ScanKit.fix n (B+6) true).congr
    intro z
    exact (decide_eq_true (Nat.lt_of_lt_of_le (hs z) (Nat.le_of_not_gt ha))).symm

def cost (F : Nat → Nat) (B : Nat) := mix (B+6) (F (leafCost B)) 0

theorem slot_visible {F : Nat → Nat} (hp : 165 ≤ p) (hr : r < 10*3^p)
    (hn : 32*p ≤ n) (hh : h ≤ 2*p+5)
    (x : State n → Nat) (hx : Field B x) (hs : SmallNat x)
    (hv : VReadable p r n (leafCost B) (F (leafCost B))) :
    Visible (cost F B) (fun z => (SeedIndex.slot (leafWidth p)
      (word (64+r) (3^p-1) h) (SeedV.v p r) (x z)).getD Op.nop) := by
  let e : Fin n := ⟨0,by omega⟩
  have hm := AlignedScan.room hr (show AlignedRoute.d p ≤ n by unfold AlignedRoute.d; omega)
  have hc : count (64+r) (3^p-1) < 2^n := by unfold count core; omega
  have ht : 2 < 2^n := by omega
  have hq : Field B (fun z => x z / leafWidth p) := by
    rw [SeedV.width_two]; exact hx.shift _
  have hqs : SmallNat (fun z => x z / leafWidth p) := by
    rw [SeedV.width_two]; exact hs.shift _
  have hj : Field (leafCost B) (fun z => x z % leafWidth p) := by
    rw [SeedV.width_two]
    exact (hx.clip _).raise (by unfold leafCost mix; omega)
  have hjs : SmallNat (fun z => x z % leafWidth p) := by
    rw [SeedV.width_two]; exact hs.clip _
  have hbound : 0 < leafWidth p := by rw [SeedV.width_two]; exact Nat.two_pow_pos _
  have hread := readable (h:=h) e (by omega) hc ht hq hqs
  have hup := hv hread hj hjs (fun z => Nat.mod_lt _ hbound)
  have hb := before e (word (64+r) (3^p-1) h).length hq hqs
  apply (Visible.split hb hup (Visible.const (B:=0) .nop)).congr
  intro z
  simp only [slot_eq,decide_eq_true_eq]

theorem slot_test {F : Nat → Nat} (hp : 165 ≤ p) (hr : r < 10*3^p)
    (hn : 32*p ≤ n) (hh : h ≤ 2*p+5)
    (x : State n → Nat) (hx : Field B x) (hs : SmallNat x)
    (hv : VReadable p r n (leafCost B) (F (leafCost B))) (test : Op → Bool) :
    Cheap (cost F B) (fun z => test ((SeedIndex.slot (leafWidth p)
      (word (64+r) (3^p-1) h) (SeedV.v p r) (x z)).getD Op.nop)) :=
  slot_visible (F:=F) hp hr hn hh x hx hs hv test

#print axioms word_four
#print axioms word_three
#print axioms tail
#print axioms view_eq
#print axioms label_cheap
#print axioms pred_field
#print axioms pred_small
#print axioms down_field
#print axioms upper_field
#print axioms observe
#print axioms readable
#print axioms slot_eq
#print axioms before
#print axioms slot_visible
#print axioms slot_test
end ReturnFocus.WordScan
