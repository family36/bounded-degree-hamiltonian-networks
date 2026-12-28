import D300Scan

/-!
A formula witnesses meaning. At budget zero it must still be a signed leaf.
A separate pair of conditional words witnesses the length, with no positive
depth requirement on the syntax. Disjoint alternatives can share one frame.
-/
namespace ReturnFocus.U11Formula
open ClockCycle
open Formula (Bits Expr val Triple)
open Guard (Frame Word act turn leftTurn rightTurn run_append act_twice commutator)

variable {n h k b q L : Nat} {P Q : Bits n → Prop} {e f : Expr n}

/-- Choose a word before the input and before the register value. -/
def Fires (L : Nat) (e : Expr n) (b : Bool) : Prop :=
  ∀ v : Frame Triple, ∃ w : Word Triple, w.length ≤ L ∧
    ∀ (x : Bits n) (y : Triple),
      Guard.run Formula.read x w y = if val x e = b then act v y else y

def Signed (L : Nat) (e : Expr n) : Prop := ∀ b : Bool, Fires L e b

structure Cert (h : Nat) (e : Expr n) : Prop where
  zero : h = 0 → D300Formula.D e ≤ 0
  words : Signed (4*4^h - 2) e

def Reads (h : Nat) (P : Bits n → Prop) : Prop :=
  ∃ e : Expr n, Cert h e ∧ ∀ x, val x e = true ↔ P x

/-- Direct length, used only within a scan. -/
def Cost (L : Nat) (P : Bits n → Prop) : Prop :=
  ∃ e : Expr n, Signed L e ∧ ∀ x, val x e = true ↔ P x

theorem Signed.raise (hs : Signed L e) (he : L ≤ k) : Signed k e := by
  intro b v
  obtain ⟨w,hw,hx⟩ := hs b v
  exact ⟨w,Nat.le_trans hw he,hx⟩

theorem Signed.neg (hs : Signed L e) : Signed L (.neg e) := by
  intro b v
  obtain ⟨w,hw,hx⟩ := hs (!b) v
  refine ⟨w,hw,?_⟩
  intro x y
  rw [hx,val]
  cases b <;> cases val x e <;> rfl

/-- The complement needs one unconditional letter, even for an empty word. -/
theorem Fires.both (ha : Fires L e true) : Signed (L+1) e := by
  intro b v
  obtain ⟨w,hw,hx⟩ := ha v
  cases b with
  | true => exact ⟨w,by omega,hx⟩
  | false =>
    refine ⟨w ++ [(n,v)],by simpa using hw,?_⟩
    intro x y
    have ht : Formula.read n x = true := by simp [Formula.read]
    rw [run_append,hx]
    cases val x e <;> simp [Guard.run,ht,act_twice]

/-- The two factors are independent and may both fire. -/
theorem Signed.meet (he : Signed L e) (hf : Signed L f) :
    Fires (4*L) (.conj e f) true := by
  intro v
  obtain ⟨l,hl,hx⟩ := he true (turn v leftTurn)
  obtain ⟨r,hr,hy⟩ := hf true (turn v rightTurn)
  refine ⟨r ++ l ++ r ++ l,?_,?_⟩
  · simp only [List.length_append]
    omega
  · intro x y
    simp only [run_append,hx,hy,val]
    by_cases hl' : val x e = true <;> by_cases hr' : val x f = true <;>
      simp [hl',hr',act_twice,commutator]

/-- Two positive words add their lengths if they cannot both fire. -/
theorem Fires.disjoint (he : Fires L e true) (hf : Fires k f true)
    (hu : ∀ x, val x e = true → val x f = true → False) :
    Fires (L+k) (.disj e f) true := by
  intro v
  obtain ⟨l,hl,hx⟩ := he v
  obtain ⟨r,hr,hy⟩ := hf v
  refine ⟨l ++ r,by rw [List.length_append]; exact Nat.add_le_add hl hr,?_⟩
  intro x y
  rw [run_append,hx,hy,val]
  cases h₁ : val x e <;> cases h₂ : val x f
  · rfl
  · rfl
  · rfl
  · exact (hu x h₁ h₂).elim

theorem Cert.of_depth (hd : D300Formula.D e ≤ h) : Cert h e := by
  refine ⟨fun hz => hz ▸ hd,?_⟩
  intro b v
  refine ⟨Formula.code v (D300Formula.nnf e (!b)),?_,?_⟩
  · have hs := D300Formula.nnf_size v e (!b)
    have hh := Nat.pow_le_pow_right (show 0 < 4 by decide) hd
    omega
  · intro x y
    rw [Formula.code_ok,D300Formula.nnf_val]
    cases b <;> cases val x e <;> rfl

theorem Cert.raise (hc : Cert h e) (he : h ≤ k) : Cert k e := by
  refine ⟨fun hk => hc.zero (by omega),hc.words.raise ?_⟩
  have := Nat.pow_le_pow_right (show 0 < 4 by decide) he
  omega

theorem Cert.and (he : Cert h e) (hf : Cert h f) : Cert (h+1) (.conj e f) := by
  refine ⟨by omega,((he.words.meet hf.words).both).raise ?_⟩
  have : 0 < 4^h := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

theorem Reads.cost (hp : Reads h P) : Cost (4*4^h - 2) P := by
  obtain ⟨e,he,hx⟩ := hp
  exact ⟨e,he.words,hx⟩

theorem Cost.reads (hp : Cost L P) (hh : 0 < h) (hl : L+2 ≤ 4*4^h) : Reads h P := by
  obtain ⟨e,he,hx⟩ := hp
  exact ⟨e,⟨by omega,he.raise (by omega)⟩,hx⟩

theorem Cost.raise (hp : Cost L P) (he : L ≤ k) : Cost k P := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨e,hd.raise he,hv⟩

theorem Cost.congr (hp : Cost L P) (he : ∀ x, P x ↔ Q x) : Cost L Q := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨e,hd,fun x => (hv x).trans (he x)⟩

/-- Include all q words even though at most one can affect the result.
    When q is zero the positive answer is the identity on every register. -/
theorem positive_union {F : Fin q → Bits n → Prop}
    (hf : ∀ i, ∃ e : Expr n, Fires L e true ∧ ∀ x, val x e = true ↔ F i x)
    (hu : ∀ x i j, F i x → F j x → i = j) :
    ∃ e : Expr n, Fires (q*L) e true ∧ ∀ x, val x e = true ↔ ∃ i, F i x := by
  induction q with
  | zero =>
    refine ⟨.neg .top,?_,?_⟩
    · exact fun _ => ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
    · intro x
      constructor
      · simp [val]
      · rintro ⟨i,_⟩
        exact Fin.elim0 i
  | succ q ih =>
    obtain ⟨e,he,ve⟩ := hf 0
    obtain ⟨f,hf',vf⟩ := ih (F:=fun i => F i.succ) (fun i => hf i.succ)
      (fun x i j hi hj => Fin.succ_inj.mp (hu x _ _ hi hj))
    have hdis : ∀ x, val x e = true → val x f = true → False := by
      intro x hx hy
      obtain ⟨j,hj⟩ := (vf x).mp hy
      exact Fin.succ_ne_zero j (hu x _ _ hj ((ve x).mp hx))
    refine ⟨.disj e f,?_,?_⟩
    · rw [Nat.succ_mul,Nat.add_comm]
      exact he.disjoint hf' hdis
    · intro x
      rw [val,Bool.or_eq_true,ve,vf]
      constructor
      · rintro (hx|⟨i,hi⟩)
        · exact ⟨0,hx⟩
        · exact ⟨i.succ,hi⟩
      · rintro ⟨i,hi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hi
        | succ i => exact Or.inr ⟨i,hi⟩

theorem Cost.exclusive {F G : Fin q → Bits n → Prop}
    (hf : ∀ i, Cost L (F i)) (hg : ∀ i, Cost L (G i))
    (hu : ∀ x i j, F i x → F j x → i = j) :
    Cost (q*(4*L)+1) (fun x => ∃ i, F i x ∧ G i x) := by
  have hc (i) : ∃ e : Expr n, Fires (4*L) e true ∧
      ∀ x, val x e = true ↔ F i x ∧ G i x := by
    obtain ⟨e,he,ve⟩ := hf i
    obtain ⟨f,hf',vf⟩ := hg i
    exact ⟨.conj e f,he.meet hf',fun x => by rw [val,Bool.and_eq_true,ve,vf]⟩
  obtain ⟨e,he,ve⟩ := positive_union (F:=fun i x => F i x ∧ G i x) hc
    (fun x i j hi hj => hu x i j hi.1 hj.1)
  exact ⟨e,he.both,ve⟩

theorem Reads.congr (hp : Reads h P) (he : ∀ x, P x ↔ Q x) : Reads h Q := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨e,hd,fun x => (hv x).trans (he x)⟩

theorem Reads.raise (hp : Reads h P) (he : h ≤ k) : Reads k P := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨e,hd.raise he,hv⟩

theorem Reads.constant (A : Prop) : Reads h (fun _ : Bits n => A) := by
  by_cases ha : A
  · exact ⟨.top,Cert.of_depth (Nat.zero_le _),by simp [val,ha]⟩
  · exact ⟨.neg .top,Cert.of_depth (Nat.zero_le _),by simp [val,ha]⟩

theorem Reads.lit (i : Fin n) : Reads 0 (fun x => x i = true) :=
  ⟨.lit i,Cert.of_depth (Nat.le_refl _),fun _ => Iff.rfl⟩

theorem Reads.neg (hp : Reads h P) : Reads h (fun x => ¬ P x) := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨.neg e,⟨hd.zero,hd.words.neg⟩,fun x => by dsimp only; rw [← hv x,val]; cases val x e <;> simp⟩

theorem Reads.and (hp : Reads h P) (hq : Reads h Q) :
    Reads (h+1) (fun x => P x ∧ Q x) := by
  obtain ⟨e,hd,hv⟩ := hp
  obtain ⟨f,hd',hv'⟩ := hq
  exact ⟨.conj e f,hd.and hd',fun x => by rw [val,Bool.and_eq_true,hv,hv']⟩

/-- For a general disjunction the two inputs may overlap. -/
theorem Reads.or (hp : Reads h P) (hq : Reads h Q) :
    Reads (h+1) (fun x => P x ∨ Q x) := by
  apply (hp.neg.and hq.neg).neg.congr
  intro x
  by_cases hx : P x <;> simp [hx]

theorem Reads.existsBits {F : Bits b → Bits n → Prop} (hf : ∀ y, Reads h (F y)) :
    Reads (h+b) (fun x => ∃ y, F y x) := by
  induction b with
  | zero =>
    apply (hf (fun _ => false)).congr
    intro x
    constructor
    · exact fun hx => ⟨_,hx⟩
    · rintro ⟨i,hi⟩
      have hi' : i = fun _ => false := by funext j; exact Fin.elim0 j
      rwa [hi'] at hi
  | succ b ih =>
    have hl := ih (F:=fun i => F (Fin.cases false i)) (fun _ => hf _)
    have hr := ih (F:=fun i => F (Fin.cases true i)) (fun _ => hf _)
    apply (hl.or hr).congr
    intro x
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact ⟨_,hi⟩
      · exact ⟨_,hi⟩
    · rintro ⟨i,hi⟩
      have hi' : i = Fin.cases (i 0) (fun j => i j.succ) := by
        funext j
        cases j using Fin.cases <;> simp
      rw [hi'] at hi
      cases he : i 0 with
      | false => left; rw [he] at hi; exact ⟨_,hi⟩
      | true => right; rw [he] at hi; exact ⟨_,hi⟩

theorem Reads.existsFin {F : Fin q → Bits n → Prop} (hb : q ≤ 2^b)
    (hf : ∀ y, Reads h (F y)) : Reads (h+b) (fun x => ∃ y, F y x) := by
  let G (i : Bits b) (x : Bits n) := if hj : (num i).val < q then F ⟨_,hj⟩ x else False
  have hg (i : Bits b) : Reads h (G i) := by
    unfold G
    by_cases hj : (num i).val < q
    · simp only [hj,↓reduceDIte]; exact hf _
    · simp only [hj,↓reduceDIte]; exact Reads.constant False
  apply (Reads.existsBits hg).congr
  intro x
  constructor
  · rintro ⟨i,hi⟩
    unfold G at hi
    split at hi
    · exact ⟨_,hi⟩
    · contradiction
  · rintro ⟨j,hj⟩
    refine ⟨binary (j.castLE hb),?_⟩
    simp only [G,num_binary,Fin.val_castLE,j.isLt,↓reduceDIte]
    exact hj

theorem Reads.forallFin {F : Fin q → Bits n → Prop} (hb : q ≤ 2^b)
    (hf : ∀ y, Reads h (F y)) : Reads (h+b) (fun x => ∀ y, F y x) := by
  apply (Reads.existsFin (F:=fun y x => ¬ F y x) hb (fun y => (hf y).neg)).neg.congr
  intro x
  simp

theorem Reads.bit_eq {f : Bits n → Bool} (hf : Reads h (fun x => f x = true)) (v : Bool) :
    Reads h (fun x => f x = v) := by
  cases v
  · exact hf.neg.congr (fun x => by cases f x <;> simp)
  · exact hf

/-- A table of four signed clock leaves uses a depth-two match of
    the four inputs followed by a depth-four disjunction of all rows.
    Repeated, complemented and constant inputs are allowed. -/
theorem Reads.table4 (f : Fin 4 → Bits n → Bool)
    (hf : ∀ j, Reads 0 (fun x => f j x = true)) (A : Bits 4 → Prop) :
    Reads 6 (fun x => A (fun j => f j x)) := by
  let row (y : Bits 4) (x : Bits n) := A y ∧ ∀ j, f j x = y j
  have hr (y : Bits 4) : Reads 2 (row y) := by
    by_cases hA : A y
    · have hm : Reads (0+2) (fun x => ∀ j, f j x = y j) :=
        Reads.forallFin (F:=fun j x => f j x = y j) (by decide)
          (fun j => Reads.bit_eq (f:=f j) (hf j) (y j))
      exact hm.congr (fun _ => ⟨fun h => ⟨hA,h⟩,And.right⟩)
    · exact (Reads.constant False).congr
        (fun _ => ⟨False.elim,fun h => hA h.1⟩)
  apply (Reads.existsBits hr).congr
  intro x
  constructor
  · rintro ⟨y,hy,hey⟩
    exact (show (fun j => f j x) = y from funext hey).symm ▸ hy
  · exact fun h => ⟨_,h,fun _ => rfl⟩


open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch

/-- The two frames together toggle exactly the target bit, including when
    all initial scratch bits are arbitrary. -/
theorem terminal_expr (e : Expr n) (H : Nat) (h : Cert H e) :
    ∃ W : List Formula.Op, W.length ≤ 224 * (4*n+1) * 4^H ∧
      ∀ (m : Nat) (hn : n ≤ m+1) (x : ClockROM.Tape m) (u i j d : Bool),
      Formula.operate W (x,(u,i,j),d) =
        (x,(u ^^ val (ClockROM.front hn x) e,i,j),d) := by
  obtain ⟨l,hl,vl⟩ := h.words true (Formula.half false)
  obtain ⟨r,hr,vr⟩ := h.words true (Formula.half true)
  let q := l ++ r
  have hq' (x : Bits n) (a i j : Bool) :
      Guard.run Formula.read x q (a,i,j) = (a ^^ val x e,i,j) := by
    unfold q
    rw [Guard.run_append,vl,vr]
    cases val x e <;> simp [Formula.both]
  refine ⟨Formula.compile n (Formula.lower q),?_,?_⟩
  · have hq : q.length ≤ 8 * 4^H := by
      unfold q
      rw [List.length_append]
      omega
    have hw : (Formula.lower q).length ≤ 224 * 4^H := by
      have := Formula.lower_size q
      omega
    exact Nat.le_trans (Formula.compile_size _ _) (by
      rw [Nat.mul_comm 224 (4*n+1),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hw)
  · intro m hn x u i j d
    rw [Formula.compile_ok hn,Formula.lower_ok,hq']

/-- The same ordinary physical word works for every suffix, tap table,
    dye, and initial state of the dirty ports. -/
theorem compile_expr_tight (a H : Nat) (e : Expr (Hierarchy.s a)) (h : Cert H e) (z : Port) :
    ∃ w : List Op, w.length ≤ 224 * (4 * Hierarchy.s a + 1) * 4^H ∧
      (∀ u ∈ w, Ordinary u) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p k) (β : Dye)
        (i : Fin (2^(Hierarchy.s a))) (y : State b),
        Assembler.run (StepAct a sz t) β w (pack (i,y)) =
          pack (i,if val (binary i) e then toggle (CellBit sz z) y else y) := by
  obtain ⟨W,hw,hW⟩ := terminal_expr e H h
  let u := FormulaMachine.fresh z
  refine ⟨W.map (FormulaMachine.emit u),by rw [List.length_map]; exact hw,
    FormulaMachine.word_ordinary u W,?_⟩
  intro p k r b sz t β i y
  let s := Hierarchy.s a
  let m := s+k+r-1
  have hp : 0 < s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hm : s+k+r = m+1 := by omega
  have hn : s ≤ m+1 := by omega
  let sz' := extend sz s
  let x := pack (i,y)
  let v := FormulaMachine.regs sz' u x
  have hs := hW m hn (FormulaMachine.tape sz' hm x) v.1.1 v.1.2.1 v.1.2.2 v.2
  have haddr : ClockROM.front hn (FormulaMachine.tape sz' hm x) = binary i :=
    FormulaMachine.front_pack sz hm hn i y
  rw [haddr] at hs
  rw [FormulaMachine.toggle sz' hm (grow a t) β u W x (val (binary i) e) hs]
  split
  · exact (FormulaMachine.flip_pack (s:=Hierarchy.s a) sz (grow a t) β z i y).trans
      (by rw [Dispatch.toggle_eq])
  · rfl


#check Fires
#print axioms Fires
#check Signed
#print axioms Signed
#check Cert
#print axioms Cert
#check Reads
#print axioms Reads
#check Cost
#print axioms Cost
#check Cert.zero
#print axioms Cert.zero
#check Cert.words
#print axioms Cert.words
#check Signed.raise
#print axioms Signed.raise
#check Signed.neg
#print axioms Signed.neg
#check Fires.both
#print axioms Fires.both
#check Signed.meet
#print axioms Signed.meet
#check Fires.disjoint
#print axioms Fires.disjoint
#check Cert.of_depth
#print axioms Cert.of_depth
#check Cert.raise
#print axioms Cert.raise
#check Cert.and
#print axioms Cert.and
#check Reads.cost
#print axioms Reads.cost
#check Cost.reads
#print axioms Cost.reads
#check Cost.raise
#print axioms Cost.raise
#check Cost.congr
#print axioms Cost.congr
#check positive_union
#print axioms positive_union
#check Cost.exclusive
#print axioms Cost.exclusive
#check Reads.congr
#print axioms Reads.congr
#check Reads.raise
#print axioms Reads.raise
#check Reads.constant
#print axioms Reads.constant
#check Reads.lit
#print axioms Reads.lit
#check Reads.neg
#print axioms Reads.neg
#check Reads.and
#print axioms Reads.and
#check Reads.or
#print axioms Reads.or
#check Reads.existsBits
#print axioms Reads.existsBits
#check Reads.existsFin
#print axioms Reads.existsFin
#check Reads.forallFin
#print axioms Reads.forallFin
#check Reads.bit_eq
#print axioms Reads.bit_eq
#check Reads.table4
#print axioms Reads.table4
#check terminal_expr
#print axioms terminal_expr
#check compile_expr_tight
#print axioms compile_expr_tight

end ReturnFocus.U11Formula
