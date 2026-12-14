import ShearIndex
import ShearBase

/-! Read all seven pin addresses and the truth table of the two-bit
control by a fixed-workspace polynomial scan. In particular the
existential in cellNeed is eliminated, not unrolled over all sites. -/
namespace ReturnFocus.ShearScan
open ClockCycle ScanKit BeforeAfter
open ShearIndex (select spare second)
open ShearGate (auxNeed cellNeed low high)
variable {m k n p r B C : Nat}

theorem touches (l : Nat) (i : Site m) :
    (∃ j : Site m, j.val < l ∧ (j = i ∨ next j = i)) ↔
      (0 < l ∧ i.val ≤ l) := by
  constructor
  · rintro ⟨j,hj,h|h⟩
    · subst i; omega
    · subst i
      have h' : (next j).val ≤ j.val+1 := Nat.mod_le _ _
      omega
  · rintro ⟨h,h'⟩
    by_cases hi : i.val = 0
    · exact ⟨i,by omega,Or.inl rfl⟩
    · let j : Fin m := ⟨i.val-1,by omega⟩
      refine ⟨j.castSucc,by simp only [j,Fin.val_castSucc]; omega,Or.inr ?_⟩
      rw [next_cast]
      exact Fin.ext (by simp only [j,Fin.val_succ]; omega)

def loN (k m i : Nat) := if i = m then k+(m+m)+1 else k+i
def hiN (k m i : Nat) := if i = m then k+(m+m) else k+(m+i)

theorem low_val (k : Nat) (i : Site m) : (low k i).val = loN k m i.val := by
  cases i using Fin.lastCases with
  | last => simp only [low,Fin.lastCases_last,loN,Fin.val_last,ite_true]; rfl
  | cast i =>
    rw [low,Fin.lastCases_castSucc,loN,Fin.val_castSucc,ite_eq_right (Nat.ne_of_lt i.isLt)]
    rfl

theorem high_val (k : Nat) (i : Site m) : (high k i).val = hiN k m i.val := by
  cases i using Fin.lastCases with
  | last => simp only [high,Fin.lastCases_last,hiN,Fin.val_last,ite_true]; rfl
  | cast i =>
    rw [high,Fin.lastCases_castSucc,hiN,Fin.val_castSucc,ite_eq_right (Nat.ne_of_lt i.isLt)]
    rfl

def bitOK (k m u l dst src : Nat) : Bool :=
  decide (u < k+(m+1)) && !(decide (u-k = dst)) && !(decide (u-k = src)) &&
    decide (0 < l) && !(decide (l < u-k))

theorem bitOK_need (k u l : Nat) (g : Shear m) (hu : u < k+(m+1)) :
    bitOK k m u l g.dst.val g.src.val =
      cellNeed l g ⟨u-k,by omega⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp only [cellNeed,decide_eq_true_eq,touches]
  simp [bitOK,hu,Fin.ext_iff]
  omega

def auxOK (u l dst : Nat) := decide (Carry.edge u < l) || decide (Carry.edge u = dst)

def firstN (k m u l dst src : Nat) :=
  if u < k then u else if bitOK k m u l dst src then loN k m (u-k) else 0

def secondN (k m u l dst src : Nat) :=
  if u < k then (if u = 0 then 1 else 0)
  else if bitOK k m u l dst src then hiN k m (u-k) else 1

def truth (k m u l dst src : Nat) : Carry.Pair → Bool :=
  if u < k then (if auxOK u l dst then Prod.fst else fun _ => true)
  else if bitOK k m u l dst src then Carry.nonzero else fun _ => true

theorem selected (a : Carry.Assign k m) (ha : ∀ j, (a j).val = Carry.edge j.val)
    (hk : 3 ≤ k) (u l : Nat) (g : Shear m) :
    let c := select a hk l g u
    c.a.val = firstN k m u l g.dst.val g.src.val ∧
    c.b.val = secondN k m u l g.dst.val g.src.val ∧
    c.f = truth k m u l g.dst.val g.src.val := by
  dsimp only
  rw [select,firstN,secondN,truth]
  by_cases hu : u < k
  · rw [dite_eq_left hu,ite_eq_left hu,ite_eq_left hu,ite_eq_left hu]
    refine ⟨rfl,?_,?_⟩
    · change (second hk ⟨u,hu⟩).val = _
      unfold second
      split <;> rfl
    · have he : auxNeed a l g ⟨u,hu⟩ = auxOK u l g.dst.val := by
        apply Bool.eq_iff_iff.mpr
        simp only [auxNeed,auxOK,decide_eq_true_eq,Bool.or_eq_true,Fin.ext_iff,ha]
      funext z
      simp only [ShearIndex.single,he]
      split <;> rfl
  · rw [dite_eq_right hu,ite_eq_right hu,ite_eq_right hu,ite_eq_right hu]
    by_cases hv : u < k+(m+1)
    · rw [dite_eq_left hv,bitOK_need k u l g hv,ShearIndex.cell]
      split
      · exact ⟨low_val _ _,high_val _ _,rfl⟩
      · exact ⟨rfl,rfl,rfl⟩
    · have e : bitOK k m u l g.dst.val g.src.val = false := by simp [bitOK,hv]
      rw [dite_eq_right hv,e]
      exact ⟨rfl,rfl,rfl⟩

/- The crude constants here measure work bits and the exponent on n+2.
They do not contribute n-dependent factors to the final arity. -/
variable {u l dst src : State n → Nat}

theorem group_le (i : Nat) : Carry.group i ≤ i := by
  unfold Carry.group
  split <;> omega

theorem edge_eq (i : Nat) : Carry.edge i = Carry.group i + Carry.group i / 2 + 1 := by
  unfold Carry.edge
  omega

theorem group_field (e : Fin n) (hu : Field B u) (cap : ∀ x, 8*(u x+128) < 2^n) :
    Field (4*B+50) (fun x => Carry.group (u x)) := by
  have su : SmallNat u := fun x => by have := cap x; omega
  have s64 : SmallNat (fun _ : State n => 64) := fun x => by dsimp only; have := cap x; omega
  have c := hu.lt (Field.const (B:=0) 64) e su s64
  have a := (hu.sub (Field.const (B:=0) 64) e su s64).shift 4
  have b := (Field.const (B:=0) 64).add a e s64 ((su.sub (fun _ => 64)).shift 4)
  apply ((Field.mux c hu b).raise (by omega : _ ≤ 4*B+50)).congr
  intro x
  simp [Carry.group]

theorem edge_field (e : Fin n) (hu : Field B u) (cap : ∀ x, 8*(u x+128) < 2^n) :
    Field (4*B+70) (fun x => Carry.edge (u x)) := by
  have sg : SmallNat (fun x => Carry.group (u x)) := fun x => by
    dsimp only; have := cap x; have := group_le (u x); omega
  have sa : SmallNat (fun x => Carry.group (u x)+Carry.group (u x)/2^1) := fun x => by
    dsimp only; have := cap x; have := group_le (u x); omega
  have s1 : SmallNat (fun _ : State n => 1) := fun x => by dsimp only; have := cap x; omega
  have hg := group_field e hu cap
  have ha := hg.add (hg.shift 1) e sg (sg.shift 1)
  have hb := ha.add (Field.const (B:=0) 1) e sa s1
  exact (hb.raise (by omega : _ ≤ 4*B+70)).congr (fun x => (edge_eq (u x)).symm)

theorem pair_field (k m : Nat) (e : Fin n) (hu : Field B u)
    (cap : ∀ x, u x+k+m+128 < 2^n) :
    Field (6*B+50) (fun x => loN k m (u x)) ∧ Field (6*B+50) (fun x => hiN k m (u x)) := by
  have su : SmallNat u := fun x => by have := cap x; omega
  have sm : SmallNat (fun _ : State n => m) := fun x => by dsimp only; have := cap x; omega
  have sk : SmallNat (fun _ : State n => k) := fun x => by dsimp only; have := cap x; omega
  have sa : SmallNat (fun _ : State n => k+m) := fun x => by dsimp only; have := cap x; omega
  have c := hu.eq (Field.const (B:=0) m) e su sm
  have a := (Field.const (B:=0) k).add hu e sk su
  have b := (Field.const (B:=0) (k+m)).add hu e sa su
  constructor
  · apply ((Field.mux c (Field.const (B:=0) (k+(m+m)+1)) a).raise
      (by omega : _ ≤ 6*B+50)).congr
    intro x; simp [loN]
  · apply ((Field.mux c (Field.const (B:=0) (k+(m+m))) b).raise
      (by omega : _ ≤ 6*B+50)).congr
    intro x; simp [hiN,Nat.add_assoc]

structure Room (k m : Nat) (u l dst src : State n → Nat) : Prop where
  cap : ∀ x, 8*(u x+k+m+128) < 2^n
  stop : ∀ x, l x ≤ m+1
  dest : ∀ x, dst x ≤ m
  source : ∀ x, src x ≤ m

structure Reads (B : Nat) (u l dst src : State n → Nat) : Prop where
  pred : Field B u
  stop : Field B l
  dest : Field B dst
  source : Field B src

theorem aux_cheap (e : Fin n) (a : Reads B u l dst src) (c : Room k m u l dst src) :
    Cheap (20*B+300) (fun x => auxOK (u x) (l x) (dst x)) := by
  have sL : SmallNat l := fun x => by have := c.cap x; have := c.stop x; omega
  have sD : SmallNat dst := fun x => by have := c.cap x; have := c.dest x; omega
  have sE : SmallNat (fun x => Carry.edge (u x)) := fun x => by
    dsimp only; have := c.cap x; have := group_le (u x); rw [edge_eq]; omega
  have he := edge_field e a.pred (fun x => by have := c.cap x; omega)
  exact ((he.lt a.stop e sE sL).merge (he.eq a.dest e sE sD) (· || ·)).raise (by omega)

theorem bit_cheap (e : Fin n) (a : Reads B u l dst src) (c : Room k m u l dst src) :
    Cheap (12*B+120) (fun x => bitOK k m (u x) (l x) (dst x) (src x)) := by
  have sL : SmallNat l := fun x => by have := c.cap x; have := c.stop x; omega
  have sD : SmallNat dst := fun x => by have := c.cap x; have := c.dest x; omega
  have sS : SmallNat src := fun x => by have := c.cap x; have := c.source x; omega
  have sU : SmallNat u := fun x => by have := c.cap x; omega
  have sK : SmallNat (fun _ : State n => k) := fun x => by dsimp only; have := c.cap x; omega
  have sW : SmallNat (fun _ : State n => k+(m+1)) := fun x => by dsimp only; have := c.cap x; omega
  have sZ : SmallNat (fun _ : State n => 0) := fun x => by dsimp only; have := c.cap x; omega
  have sub := a.pred.sub (Field.const (B:=0) k) e sU sK
  have sV := sU.sub (fun _ => k)
  have h1 := a.pred.lt (Field.const (B:=0) _) e sU sW
  have h2 := (sub.eq a.dest e sV sD).neg
  have h3 := (sub.eq a.source e sV sS).neg
  have h4 := (Field.const (B:=0) 0).lt a.stop e sZ sL
  have h5 := (a.stop.lt sub e sL sV).neg
  have h := (((h1.merge h2 (· && ·)).merge h3 (· && ·)).merge h4 (· && ·)).merge h5 (· && ·)
  exact h.raise (by omega)

theorem pin_fields (e : Fin n) (a : Reads B u l dst src) (c : Room k m u l dst src) :
    Field (60*B+500) (fun x => firstN k m (u x) (l x) (dst x) (src x)) ∧
    Field (60*B+500) (fun x => secondN k m (u x) (l x) (dst x) (src x)) ∧
    Field (60*B+500) (fun x => if u x = 2 then 1 else 2) := by
  have su : SmallNat u := fun x => by have := c.cap x; omega
  have sk : SmallNat (fun _ : State n => k) := fun x => by dsimp only; have := c.cap x; omega
  have sz : SmallNat (fun _ : State n => 0) := fun x => by dsimp only; have := c.cap x; omega
  have s2 : SmallNat (fun _ : State n => 2) := fun x => by dsimp only; have := c.cap x; omega
  have isAux := a.pred.lt (Field.const (B:=0) k) e su sk
  have isCell := bit_cheap e a c
  have isZero := a.pred.eq (Field.const (B:=0) 0) e su sz
  have isTwo := a.pred.eq (Field.const (B:=0) 2) e su s2
  have h := a.pred.sub (Field.const (B:=0) k) e su sk
  have pair := pair_field k m e h (fun x => by have := c.cap x; omega)
  have bank := Field.mux isZero (Field.const (B:=0) 1) (Field.const (B:=0) 0)
  refine ⟨?_,?_,?_⟩
  · have hf := Field.mux isAux a.pred (Field.mux isCell pair.1 (Field.const (B:=0) 0))
    exact (hf.raise (by omega : _ ≤ 60*B+500)).congr (fun x => by simp [firstN])
  · have hf := Field.mux isAux bank (Field.mux isCell pair.2 (Field.const (B:=0) 1))
    exact (hf.raise (by omega : _ ≤ 60*B+500)).congr (fun x => by simp [secondN])
  · have hf := Field.mux isTwo (Field.const (B:=0) 1) (Field.const (B:=0) 2)
    exact (hf.raise (by omega : _ ≤ 60*B+500)).congr (fun x => by simp)

theorem truth_cheap (e : Fin n) (a : Reads B u l dst src) (c : Room k m u l dst src)
    (test : (Carry.Pair → Bool) → State n → Bool) (ht : ∀ f, Cheap C (test f)) :
    Cheap (80*B+4*C+1000)
      (fun x => test (truth k m (u x) (l x) (dst x) (src x)) x) := by
  have su : SmallNat u := fun x => by have := c.cap x; omega
  have sk : SmallNat (fun _ : State n => k) := fun x => by dsimp only; have := c.cap x; omega
  have isAux := a.pred.lt (Field.const (B:=0) k) e su sk
  have h1 := (aux_cheap e a c).split (ht Prod.fst) (ht (fun _ => true))
  have h2 := (bit_cheap e a c).split (ht Carry.nonzero) (ht (fun _ => true))
  apply ((isAux.split h1 h2).raise (by omega : _ ≤ 80*B+4*C+1000)).congr
  intro x
  simp only [truth,decide_eq_true_eq]
  split <;> split <;> rfl

variable {g : State n → Shear m}

def pins (a : Carry.Assign k m) (hk : 3 ≤ k) (g : State n → Shear m)
    (l u : State n → Nat) (x : State n) :=
  (select a hk (l x) (g x) (u x)).pin (CarryLeaf.Quad.aux _ (spare hk (u x)))

theorem pins_field (e : Fin n) (a : Carry.Assign k m)
    (ha : ∀ j, (a j).val = Carry.edge j.val) (hk : 3 ≤ k)
    (v : Reads B u l (fun x => (g x).dst.val) (fun x => (g x).src.val))
    (c : Room k m u l (fun x => (g x).dst.val) (fun x => (g x).src.val))
    (i : Leaf.Wire 6) : Field (60*B+500) (fun x => (pins a hk g l u x i).val) := by
  have hz (x : State n) := selected a ha hk (u x) (l x) (g x)
  obtain ⟨h1,h2,h3⟩ := pin_fields e v c
  cases i with
  | none =>
    apply h3.congr
    intro x
    change _ = (spare hk (u x)).val
    unfold spare; split <;> rfl
  | some i =>
    change Field _ (fun x => ((select a hk (l x) (g x) (u x)).pos i).val)
    cases i using Fin.addCases (m:=4) (n:=2) with
    | right i =>
      simp only [CarryLeaf.Selector.pos,Fin.addCases_right,CarryLeaf.Selector.extra]
      by_cases h : i.val = 0
      · simp only [h,ite_true]
        exact h1.congr (fun x => (hz x).1.symm)
      · simp only [h,ite_false]
        exact h2.congr (fun x => (hz x).2.1.symm)
    | left i =>
      have hd := pair_field k m e v.dest (fun x => by
        have hl := c.dest x; have hc := c.cap x; dsimp only at *; omega)
      have hs := pair_field k m e v.source (fun x => by
        have hl := c.source x; have hc := c.cap x; dsimp only at *; omega)
      simp only [CarryLeaf.Selector.pos,Fin.addCases_left,ShearGate.pos]
      by_cases h0 : i.val = 0
      · simp only [h0,ite_true,low_val]
        exact hd.1.raise (by omega)
      by_cases h1 : i.val = 1
      · simp only [ite_eq_right h0,ite_eq_left h1,high_val]
        exact hd.2.raise (by omega)
      by_cases h2 : i.val = 2
      · simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_left h2,low_val]
        exact hs.1.raise (by omega)
      · simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,high_val]
        exact hs.2.raise (by omega)

#print axioms touches
#print axioms selected
#print axioms edge_field
#print axioms bit_cheap
#print axioms truth_cheap
#print axioms pins_field
end ReturnFocus.ShearScan
