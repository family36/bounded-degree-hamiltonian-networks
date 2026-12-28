import D300Formula

/-!
A compositional depth calculus for clock predicates. Each step of a
scan may have its own transition table and its own input addresses.
-/
namespace ReturnFocus.D300Formula
open ClockCycle
open Formula (Bits Expr val)
variable {n h k b t q L : Nat} {P Q : Bits n → Prop}

def Reads (h : Nat) (P : Bits n → Prop) : Prop :=
  ∃ e : Expr n, D e ≤ h ∧ ∀ x, val x e = true ↔ P x

theorem Reads.congr (hp : Reads h P) (he : ∀ x, P x ↔ Q x) : Reads h Q := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨e,hd,fun x => (hv x).trans (he x)⟩

theorem Reads.raise (hp : Reads h P) (he : h ≤ k) : Reads k P := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨e,Nat.le_trans hd he,hv⟩

theorem Reads.constant (A : Prop) : Reads h (fun _ : Bits n => A) := by
  by_cases ha : A
  · exact ⟨.top,Nat.zero_le _,by simp [val,ha]⟩
  · exact ⟨.neg .top,Nat.zero_le _,by simp [val,ha]⟩

theorem Reads.lit (i : Fin n) : Reads 0 (fun x => x i = true) :=
  ⟨.lit i,Nat.le_refl _,fun _ => Iff.rfl⟩

theorem Reads.neg (hp : Reads h P) : Reads h (fun x => ¬ P x) := by
  obtain ⟨e,hd,hv⟩ := hp
  exact ⟨.neg e,hd,fun x => by dsimp only; rw [← hv x,val]; cases val x e <;> simp⟩

theorem Reads.and (hp : Reads h P) (hq : Reads h Q) :
    Reads (h+1) (fun x => P x ∧ Q x) := by
  obtain ⟨e,hd,hv⟩ := hp
  obtain ⟨f,hd',hv'⟩ := hq
  exact ⟨.conj e f,by rw [D]; omega,fun x => by rw [val,Bool.and_eq_true,hv,hv']⟩

theorem Reads.or (hp : Reads h P) (hq : Reads h Q) :
    Reads (h+1) (fun x => P x ∨ Q x) := by
  obtain ⟨e,hd,hv⟩ := hp
  obtain ⟨f,hd',hv'⟩ := hq
  exact ⟨.disj e f,by rw [D]; omega,fun x => by rw [val,Bool.or_eq_true,hv,hv']⟩

theorem any_depth (f : Bits b → Expr n) (hf : ∀ y, D (f y) ≤ h) :
    D (Formula.anyBits b f) ≤ h + b := by
  induction b with
  | zero => exact hf _
  | succ b ih =>
    have hl := ih (fun x => f (Fin.cases false x)) (fun _ => hf _)
    have hr := ih (fun x => f (Fin.cases true x)) (fun _ => hf _)
    rw [Formula.anyBits,D]
    omega

theorem Reads.existsBits {F : Bits b → Bits n → Prop} (hf : ∀ y, Reads h (F y)) :
    Reads (h+b) (fun x => ∃ y, F y x) := by
  let f := fun y => Classical.choose (hf y)
  have he (y) : D (f y) ≤ h ∧ ∀ x, val x (f y) = true ↔ F y x :=
    Classical.choose_spec (hf y)
  refine ⟨Formula.anyBits b f,any_depth f (fun y => (he y).1),?_⟩
  intro x
  rw [Formula.anyBits_ok]
  exact exists_congr (fun y => (he y).2 x)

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

variable {σ : Type}

/-- Apply steps in increasing order at addresses j through j+l-1. -/
def walk (step : Nat → Bits n → σ → σ) (x : Bits n) (j : Nat) : Nat → σ → σ
  | 0, u => u
  | l+1, u => step (j+l) x (walk step x j l u)

theorem walk_add (step : Nat → Bits n → σ → σ) (x : Bits n) (j l r : Nat) (u : σ) :
    walk step x j (l+r) u = walk step x (j+l) r (walk step x j l u) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.add_succ,walk,ih,walk,Nat.add_assoc]

/-- The left half can be shorter than 2^t. This covers nonpowers of
    two, including zero, without constructing identity padding. -/
theorem Reads.scan (step : Nat → Bits n → Fin q → Fin q) (hq : q ≤ 8)
    (he : ∀ j, j < L → ∀ u v, Reads h (fun x => step j x u = v))
    {j l : Nat} (hl : l ≤ 2^t) (hend : j+l ≤ L) (u v : Fin q) :
    Reads (h+4*t) (fun x => walk step x j l u = v) := by
  induction t generalizing j l u v with
  | zero =>
    cases l with
    | zero => exact Reads.constant (u = v)
    | succ l =>
      have : l = 0 := by simp at hl; omega
      subst l
      exact he j (by omega) u v
  | succ t ih =>
    let a := l / 2
    let c := l - a
    have hs : l = a+c := by omega
    rw [Nat.pow_succ] at hl
    have hm (w : Fin q) :
        Reads (h+4*t+1) (fun x =>
          walk step x j a u = w ∧ walk step x (j+a) c w = v) :=
      (ih (j:=j) (l:=a) (by omega) (by omega) u w).and
        (ih (j:=j+a) (l:=c) (by omega) (by omega) w v)
    have hp := Reads.existsFin (b:=3) hq hm
    apply (hp.raise (show h+4*t+1+3 ≤ h+4*(t+1) by omega)).congr
    intro x
    rw [hs,walk_add]
    exact ⟨fun ⟨w,hw,hv⟩ => by rw [hw]; exact hv,fun h' => ⟨_,rfl,h'⟩⟩

/-- In particular q=5 covers four streams plus a constant and q=6
    covers the action of the route on a single point. -/
theorem Reads.scan4 (hq : q ≤ 8) (ht : L ≤ 2^t)
    (f : Nat → Fin 4 → Bits n → Bool)
    (hf : ∀ j, j < L → ∀ i, Reads 0 (fun x => f j i x = true))
    (δ : Nat → Bits 4 → Fin q → Fin q) (u v : Fin q) :
    Reads (6+4*t) (fun x =>
      walk (fun j y => δ j (fun i => f j i y)) x 0 L u = v) := by
  apply Reads.scan (L:=L) _ hq _ ht (by omega)
  intro j hj a b
  exact Reads.table4 (f j) (hf j hj) (fun y => δ j y a = b)

#check Reads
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
#check any_depth
#print axioms any_depth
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
#check walk_add
#print axioms walk_add
#check Reads.scan
#print axioms Reads.scan
#check Reads.scan4
#print axioms Reads.scan4
end ReturnFocus.D300Formula
