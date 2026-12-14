import TripleScan
import QuadScan
import WordScan

/-! Using the actual addresses of individual carry leaves, not a table
    of a priori unbounded physical programs. -/
namespace ReturnFocus.SeedVis
open ClockCycle
open ScanKit (Cheap Field SmallNat)
open AlignedScan (Visible Readable mix)
open WordScan (ReadableLeaf tag i₃ i₄ upper frame₃ frame₄ pred)
open SeedLower (Task)
open Locality (Op)
open SeedV (raw enough)
open SeedLeaf (threeSel fourSel dirty)
open AlignedRoute (Slot d)
variable {k m n p r B : Nat} {α : Type}
variable {l : State n → Task p r} {i : State n → Nat}

def gateCost (B : Nat) := PinScan.cost (PinScan.localCost B+B)

theorem gate (hk : k ≤ 4) (repr : α → Leaf.Bits k)
    (v : State n → Guard.Frame α) (f : State n → Leaf.Pair → Bool)
    (pin : State n → Leaf.Wire (k+2) → Fin (Route.n p r))
    (hv : ∀ t : Guard.Frame α → (Leaf.Pair → Bool) → Bool, Cheap B (fun x => t (v x) (f x)))
    (hp : ∀ q, Field B (fun x => (pin x q).val))
    (hi : Field B i) (hu : ∀ x, i x < 2^12) :
    Readable (gateCost B) (fun x =>
      ((Leaf.lower (Leaf.gated repr (v x) (f x)))[i x]?).map (CarryLeaf.rename (pin x))) :=
  PinScan.readable _ pin
    (fun t => (PinScan.localRead repr v f i hv hi hu t).raise (Nat.le_add_right _ _))
    (fun q => (hp q).raise (Nat.le_add_left _ _)) (by omega)

def window (p r : Nat) : Task p r → Carry.Window (Route.n p r)
  | .three w _ => w
  | _ => ⟨0,⟨2,by have := enough p r; omega⟩,by change 1 < 2; decide⟩

def row (hm : 0 < m) : Carry.Leaf k m → Fin m
  | .four u _ => u
  | _ => ⟨0,hm⟩

def lift₃ (p r : Nat) (a : Task p r) : Task p r :=
  .three (window p r a) (pred a,frame₃ a)

def lift₄ (hm : 0 < m) (a : Carry.Leaf k m) : Carry.Leaf k m :=
  .four (row hm a) (pred a,frame₄ a)

def feed (B : Nat) := mix B B B

theorem le_feed (B : Nat) : B ≤ feed B := by unfold feed mix; omega

def threeCost (B : Nat) := gateCost (TripleScan.cost (feed B))

theorem lower (e : Fin n) (hN : Route.n p r ≤ 2^n) (hl : ReadableLeaf B l)
    (hi : Field B i) (hu : ∀ x, i x < 2^12) :
    Readable (threeCost B) (fun x => (raw p r (lift₃ p r (l x)))[i x]?) := by
  let w := fun x => window p r (l x)
  have ht : Field (feed B) (fun x => (w x).t) := by
    apply (hl.i₃.raise (le_feed B)).congr
    intro x
    unfold w
    cases l x <;> rfl
  have hb : Field (feed B) (fun x => (w x).upper.val) := by
    have he := hl.tag (fun a => decide (a = .three))
    apply (Field.mux he hl.upper (Field.const (B:=B) 2)).congr
    intro x
    unfold w
    cases l x <;> rfl
  have ht' := TripleScan.triple (w:=w) (enough p r) e hN ht hb
    (hl.pred.raise (le_feed B)) hl.small
  let c := fun x => threeSel (w x) (enough p r) (pred (l x))
  have hv := ht'.2 (fun x => frame₃ (l x)) (fun t => (hl.frame₃ t).raise (le_feed B))
  have hg := gate (by decide : 3 ≤ 4) Leaf.three (fun x => frame₃ (l x))
    (fun x => (c x).f) (fun x => (c x).pin (dirty (enough p r) (c x))) hv ht'.1
    (hi.raise (Nat.le_trans (le_feed B) (TripleScan.le_cost _))) hu
  exact hg.congr (fun x => (SeedLeaf.three_at (enough p r) (w x) (pred (l x))
    (frame₃ (l x)) (i x)).symm)

def lowCost (B : Nat) := mix (2*(B+6)+1) B B

theorem low (e : Fin n) (hn : 12 ≤ n) (hi : Field B i) (hu : ∀ x, i x < 2^12) :
    Readable (lowCost B) (fun x => (raw p r .lowNOT)[i x]?) := by
  have he := hi.eq (Field.const (B:=B) 0) e
    (fun x => Nat.lt_of_lt_of_le (hu x) (Nat.pow_le_pow_right (by decide) hn))
    (fun _ => Nat.two_pow_pos _)
  rw [Nat.max_self] at he
  have h1 : Readable B (fun _ : State n => (some (.neg 0) : Slot p r)) := Readable.const _
  have h0 : Readable B (fun _ : State n => (none : Slot p r)) := Readable.const _
  apply (Readable.mux he h1 h0).congr
  intro x
  cases i x with
  | zero => rfl
  | succ t => simp [raw,SeedLeaf.word]

#print axioms lower
#print axioms low


def combineCost (B C : Nat) := mix B C (mix B (threeCost B) (lowCost B))

theorem combine {C : Nat} (e : Fin n) (hn : 12 ≤ n) (hN : Route.n p r ≤ 2^n)
    (hm : 0 < 3^p-1) (hl : ReadableLeaf B l) (hi : Field B i) (hu : ∀ x, i x < 2^12)
    (hf : Readable C (fun x => (raw p r (lift₄ hm (l x)))[i x]?)) :
    Readable (combineCost B C) (fun x => (raw p r (l x))[i x]?) := by
  have ht := lower e hN hl hi hu
  have hb := low (p:=p) (r:=r) e hn hi hu
  have is3 := hl.tag (fun a => decide (a = .three))
  have is4 := hl.tag (fun a => decide (a = .four))
  apply (Readable.mux is4 hf (Readable.mux is3 ht hb)).congr
  intro x
  cases l x with
  | four a z => cases z; rfl
  | three w z => cases z; rfl
  | lowNOT => rfl

def slotCost (B C : Nat) := AlignedScan.cost (B + combineCost B C)

theorem padded {C : Nat} (hr : r < 10*3^p) (hn : d p ≤ n)
    (hx : Field B i) (hs : SmallNat i) (hu : ∀ z, i z < PaddedLeaf.leafWidth p)
    (hg : Readable (combineCost B C)
      (fun z => (raw p r (l z))[i z / 2^(d p)]?)) :
    Visible (slotCost B C) (fun z => ((SeedV.v p r (l z))[i z]?).getD Op.nop) := by
  intro test
  have hj := (hx.clip (d p)).raise (show B ≤ B+combineCost B C from Nat.le_add_right _ _)
  apply (AlignedScan.lookup_cheap hr hn (hg.raise (Nat.le_add_left _ _)) hj
    (hs.clip (d p)) test).congr
  intro z
  have hi : i z / 2^(d p) < 2^12 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hu z)
  have he := SeedV.read hr (l z) hi (Nat.mod_lt (i z) (Nat.two_pow_pos (d p)))
  rw [Nat.mul_comm (i z / 2^(d p)),Nat.div_add_mod] at he
  exact congrArg (fun g => test (Option.getD g Op.nop)) he.symm

theorem rows (hp : 165 ≤ p) : 0 < 3^p-1 := by
  cases p with
  | zero => omega
  | succ p =>
    have h : 0 < 3^p := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

#print axioms combine
#print axioms padded


def fourCost (B : Nat) := gateCost (QuadScan.cost B)

theorem upperGate (e : Fin n) (hN : Route.n p r ≤ 2^n) (hm : 0 < 3^p-1)
    (hl : ReadableLeaf B l) (hi : Field B i) (hu : ∀ x, i x < 2^12) :
    Readable (fourCost B) (fun x => (raw p r (lift₄ hm (l x)))[i x]?) := by
  let a := fun x => row hm (l x)
  have ha : Field B (fun x => (a x).val) := by
    apply hl.i₄.congr
    intro x
    unfold a
    cases l x <;> rfl
  have hq := QuadScan.quad (k:=64+r) (i:=a) (enough p r) e hN ha hl.pred hl.small
  let c := fun x => fourSel (64+r) (a x) (enough p r) (pred (l x))
  have hv := hq.2 (fun x => frame₄ (l x)) hl.frame₄
  have hg := gate (by decide : 4 ≤ 4) Leaf.four (fun x => frame₄ (l x))
    (fun x => (c x).f) (fun x => (c x).pin (dirty (enough p r) (c x))) hv hq.1
    (hi.raise (QuadScan.le_cost B)) hu
  exact hg.congr (fun x => (SeedLeaf.four_at (enough p r) (a x) (pred (l x))
    (frame₄ (l x)) (i x)).symm)

def cost (B : Nat) := slotCost B (fourCost B)

theorem vreadable (hp : 165 ≤ p) (hr : r < 10*3^p) (hn : 32*p ≤ n) :
    WordScan.VReadable p r n B (cost B) := by
  intro l hl x hx hs hi
  have hd : d p ≤ n := by unfold d; omega
  have hN : Route.n p r ≤ 2^n := by have h := (AlignedScan.room hr hd).1; omega
  have hu : ∀ z, x z / 2^(d p) < 2^12 :=
    fun z => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hi z)
  let e : Fin n := ⟨0,by omega⟩
  have hf := upperGate e hN (rows hp) hl (hx.shift (d p)) hu
  have h := combine e (by omega) hN (rows hp) hl (hx.shift (d p)) hu hf
  exact padded hr hd hx hs hi h

theorem visible (hp : 165 ≤ p) (hr : r < 10*3^p)
    (_hc : 10*3^p < 16*(2*3^p/3-64)) (hn : 32*p ≤ n) (hl : ReadableLeaf B l)
    {x : State n → Nat} (hx : Field B x) (hs : SmallNat x) (hi : ∀ z, x z < PaddedLeaf.leafWidth p) :
    Visible (cost B) (fun z => ((SeedV.v p r (l z))[x z]?).getD Op.nop) :=
  vreadable hp hr hn hl hx hs hi

theorem slot_visible (hp : 165 ≤ p) (hr : r < 10*3^p) (hn : 32*p ≤ n)
    {h : Nat} (hh : h ≤ 2*p+5) (x : State n → Nat) (hx : Field B x) (hs : SmallNat x) :
    Visible (WordScan.cost cost B) (fun z =>
      (SeedIndex.slot (PaddedLeaf.leafWidth p)
        (SeedIndex.word (64+r) (3^p-1) h) (SeedV.v p r) (x z)).getD Op.nop) :=
  WordScan.slot_visible (F:=cost) hp hr hn hh x hx hs (vreadable hp hr hn)

#print axioms upperGate
#print axioms vreadable
#print axioms visible
#print axioms slot_visible
end ReturnFocus.SeedVis
