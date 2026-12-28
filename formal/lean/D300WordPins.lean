import SeedV
import ShearIndex

/- Pins for sections 3 and 4. For consecutive low windows starting below 4,
   use 6,7,8 instead of searching for unused wires starting from 0. -/
namespace ReturnFocus.D300Word
open ClockCycle CarryLeaf PinnedLeaf
open Locality (Op)
open SeedLower (Task hardware)
variable {n k m p r c : Nat} {t : Fin c → Fin n}

structure Pins (t : Fin c → Fin n) where
  sel : Selector t
  spare : Fin n
  away : Away sel.pos spare

def bindPins (s : Selector t) (d : Fin n) (ht : Away t d)
    (ha : s.a ≠ d) (hb : s.b ≠ d) : Pins t :=
  ⟨s,d,by
    intro i
    cases i using Fin.addCases with
    | left i => rw [Selector.pos,Fin.addCases_left]; exact ht _
    | right i =>
      rw [Selector.pos,Fin.addCases_right,Selector.extra]
      split
      · exact ha
      · exact hb⟩

/-- The first two unused wires in the triple beginning at b. -/
def unary (b : Nat) (fit : b+2 < n)
    (free : ∀ i : Fin n, b ≤ i.val → i.val ≤ b+2 → Away t i)
    (a : Fin n) (ha : Away t a) (f : Bool → Bool) : Pins t :=
  let y : Fin n := ⟨if a.val = b then b+1 else b,by split <;> omega⟩
  let z : Fin n := ⟨if a.val ≤ b+1 ∧ b ≤ a.val then b+2 else b+1,by split <;> omega⟩
  bindPins ⟨a,y,ha,free y (by dsimp [y]; split <;> omega) (by dsimp [y]; split <;> omega),
    Fin.ne_of_val_ne (by dsimp [y]; split <;> omega),fun x => f x.1⟩ z
    (free z (by dsimp [z]; split <;> omega) (by dsimp [z]; split <;> omega))
    (Fin.ne_of_val_ne (by dsimp [z]; split <;> omega))
    (Fin.ne_of_val_ne (by dsimp [z,y]; split <;> split <;> omega))

def empty (b : Nat) (fit : b+2 < n)
    (free : ∀ i : Fin n, b ≤ i.val → i.val ≤ b+2 → Away t i) : Pins t :=
  unary b fit free ⟨b,by omega⟩ (free _ (Nat.le_refl _) (by dsimp; omega)) (fun _ => true)

theorem quadFree (hk : 3 ≤ k) (i : Fin m) (j : Fin (Carry.size k m))
    (_ : 0 ≤ j.val) (hj : j.val ≤ 0+2) : Away (Quad.pos k i) j := by
  let a : Fin k := ⟨j.val, by omega⟩
  have e : j = Quad.aux m a := Fin.ext rfl
  rw [e]
  exact Quad.aux_off _ _ _

def patchPins (hk : 3 ≤ k) (i : Fin m) (j : Nat) : Pins (Quad.pos k i) :=
  let fit : 0+2 < Carry.size k m := by unfold Carry.size Carry.rest; omega
  if hj : j < k then
    unary 0 fit (quadFree hk i) (Quad.aux m ⟨j,hj⟩) (Quad.aux_off _ _ _) id
  else if hu : j < k+m then
    let u : Fin m := ⟨j-k,by omega⟩
    if h : u = i then empty 0 fit (quadFree hk i)
    else
      let s : Selector (Quad.pos k i) :=
        ⟨Quad.lo k u,Quad.hi k u,(Quad.other_off k i u h).1,
          (Quad.other_off k i u h).2,Quad.diff k u u,Carry.test i.val u⟩
      bindPins s (Quad.aux m ⟨0,by omega⟩) (Quad.aux_off _ _ _)
        (Fin.ne_of_val_ne (by simp only [s,Quad.lo,Quad.aux,Fin.val_castSucc,
          Fin.val_natAdd,Fin.val_castAdd]; omega))
        (Fin.ne_of_val_ne (by simp only [s,Quad.hi,Quad.aux,Fin.val_castSucc,
          Fin.val_natAdd,Fin.val_castAdd]; omega))
  else empty 0 fit (quadFree hk i)

theorem patch_read (hk : 3 ≤ k) (i : Fin m) (j : Nat) (x : Carry.Data k m) :
    let s := (patchPins hk i j).sel
    s.f (s.pair (Carry.pack x)) = (Carry.patchBlock k i).readAt j x := by
  dsimp only
  rw [patchPins,Carry.Block.readAt]
  by_cases h : j < k
  · rw [dite_eq_left h,dite_eq_left (by omega : j < k+m)]
    change Carry.pack x (Quad.aux m ⟨j,h⟩) =
      (Carry.patchBlock k i).tests x ((⟨j,h⟩ : Fin k).castAdd m)
    simp only [Quad.aux_get,Carry.patchBlock,Carry.join,Fin.addCases_left]
  rw [dite_eq_right h]
  by_cases hu : j < k+m
  · let u : Fin m := ⟨j-k,by omega⟩
    have e : (⟨j,hu⟩ : Fin (k+m)) = u.natAdd k :=
      Fin.ext (by simp only [u,Fin.val_natAdd]; omega)
    rw [dite_eq_left hu,dite_eq_left hu,e]
    dsimp only [u]
    by_cases eq : (⟨j-k,by omega⟩ : Fin m) = i
    · simp only [dite_eq_left eq,Carry.patchBlock,Carry.join,Fin.addCases_right,
        ite_eq_left eq]
      rfl
    · simp only [dite_eq_right eq,Carry.patchBlock,Carry.join,Fin.addCases_right,
        ite_eq_right eq]
      change Carry.test i.val u (Carry.pack x (Quad.lo k u),Carry.pack x (Quad.hi k u)) = _
      rw [Quad.lo_get,Quad.hi_get]
  · rw [dite_eq_right hu,dite_eq_right hu]
    rfl

def startPin (v : Nat) := if v < 4 then 6 else 0

theorem tripleFree (w : Carry.Window n) (hw : w.upper.val = w.t+2)
    (i : Fin n) (h₁ : startPin w.t ≤ i.val) (h₂ : i.val ≤ startPin w.t+2) :
    Away (Triple.pos w) i := by
  intro u
  apply Fin.ne_of_val_ne
  unfold startPin at *
  rcases three_cases u with rfl|rfl|rfl
  · change w.t ≠ i.val; split at h₁ <;> split at h₂ <;> omega
  · change w.t+1 ≠ i.val; split at h₁ <;> split at h₂ <;> omega
  · change w.upper.val ≠ i.val; split at h₁ <;> split at h₂ <;> omega

/-- Only the consecutive case occurs in SeedIndex.falling. -/
def lowerPins (hn : 9 ≤ n) (w : Carry.Window n) (j : Nat) : Pins (Triple.pos w) :=
  if hw : w.upper.val = w.t+2 then
    let b := startPin w.t
    let fit : b+2 < n := by unfold b startPin; split <;> omega
    if h : j < w.t then
      let a : Fin n := ⟨j,Nat.lt_trans h w.low.isLt⟩
      unary b fit (tripleFree w hw) a (by
        intro i
        apply Fin.ne_of_val_ne
        rcases three_cases i with rfl|rfl|rfl
        · exact Nat.ne_of_gt h
        · exact Nat.ne_of_gt (Nat.lt_succ_of_lt h)
        · exact Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_of_lt h) w.lt)) id
    else empty b fit (tripleFree w hw)
  else
    let s := SeedLeaf.threeSel w (by omega) j
    ⟨s,SeedLeaf.dirty (by omega) s,SeedLeaf.dirty_away (by omega) (by decide) s⟩

theorem lower_read (hn : 9 ≤ n) (w : Carry.Window n) (j : Nat) (x : State n) :
    let s := (lowerPins hn w j).sel
    s.f (s.pair x) = w.block.readAt j x := by
  dsimp only
  rw [lowerPins]
  split
  next _ =>
    by_cases h : j < w.t
    · rw [dite_eq_left h,Carry.Block.readAt,dite_eq_left h]; rfl
    · rw [dite_eq_right h,Carry.Block.readAt,dite_eq_right h]; rfl
  next _ => exact SeedLeaf.three_read _ _ _ _

theorem enough (p r : Nat) : 9 ≤ Route.n p r := by
  unfold Route.n Carry.size Carry.rest; omega

def raw (p r : Nat) : Task p r → PaddedLeaf.Gates p r
  | .three w (j,v) =>
    let a := lowerPins (enough p r) w j
    installed (Triple.layout w) v a.sel a.spare
  | .four i (j,v) =>
    let a := patchPins (ShearIndex.enough r) i j
    installed (Quad.layout _ i) v a.sel a.spare
  | .lowNOT => [.neg 0]

theorem raw_length (l : Task p r) : (raw p r l).length ≤ 2496 := by
  cases l with
  | three w l => exact installed_length (Triple.layout w) l.2 _ _ (by decide)
  | four i l => exact installed_length (Quad.layout _ i) l.2 _ _ (by decide)
  | lowNOT => exact SeedLeaf.word_length (SeedV.enough p r) .lowNOT

theorem raw_valid (l : Task p r) : ∀ g ∈ raw p r l, g.Valid := by
  cases l with
  | three w l =>
    let a := lowerPins (enough p r) w l.1
    exact installed_valid (Triple.layout w) l.2 a.sel _ a.away
  | four i l =>
    let a := patchPins (ShearIndex.enough r) i l.1
    exact installed_valid (Quad.layout _ i) l.2 a.sel _ a.away
  | lowNOT => exact SeedLeaf.word_valid (SeedV.enough p r) .lowNOT

theorem raw_ok (l : Task p r) (x : State (Route.n p r)) :
    Borrow.run (raw p r l) x = l.act x := by
  cases l with
  | three w l =>
    let a := lowerPins (enough p r) w l.1
    exact installed_run (Triple.layout w) l.1 l.2 a.sel _ a.away
      (lower_read (enough p r) w l.1) Leaf.three_inj x
  | four i l =>
    let a := patchPins (ShearIndex.enough r) i l.1
    have e := installed_run (Quad.layout _ i) l.1 l.2 a.sel _ a.away
      (patch_read (ShearIndex.enough r) i l.1) Leaf.four_inj
      (Carry.unpack (k:=64+r) (m:=3^p-1) x)
    rw [Carry.pack_unpack] at e
    exact e
  | lowNOT => exact SeedLeaf.word_ok (SeedV.enough p r) .lowNOT x

def physical (p r : Nat) (l : Task p r) : List Op := PaddedLeaf.render p r (raw p r l)

theorem physical_length (hr : r < 10*3^p) (l : Task p r) :
    (physical p r l).length = PaddedLeaf.leafWidth p :=
  PaddedLeaf.render_length hr _ (raw_length l)

theorem terms (hp : 20 ≤ p) (hr : r < 10*3^p) :
    SeedLower.Terms 10 p r (physical p r) := by
  intro l
  refine ⟨?_,PaddedLeaf.render_ord p r _,fun β x => ?_⟩
  · rw [physical_length hr,SeedV.width_two]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [physical,PaddedLeaf.render_ok p r _ (raw_valid l),raw_ok]

#check raw_ok
#print axioms patch_read
#print axioms lower_read
#print axioms raw_length
#print axioms raw_valid
#print axioms raw_ok
#print axioms physical_length
#print axioms terms
end ReturnFocus.D300Word
