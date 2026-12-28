import D300Fields
import D300Capacity
import D300Within

/-!
A conjunction of arbitrarily many signed literals still costs only
the depth of a single mask on the original n clock bits. This gives
full, untruncated equality tests and constant upper-bound tests.
-/
namespace ReturnFocus.D300Formula
open Formula (Bits Expr val)
open BinaryScan (bit)
variable {n T c : Nat} {u : Bits n → Nat}

theorem leaf_agree (S : Bits n → Prop) (hs : ∃ y, S y) (x : Bits n)
    (hx : ∀ i, ∃ y, S y ∧ y i = x i) (e : Expr n) (hd : D e ≤ 0) :
    ∃ y, S y ∧ val x e = val y e := by
  induction e with
  | top =>
    obtain ⟨y,hy⟩ := hs
    exact ⟨y,hy,rfl⟩
  | lit i =>
    obtain ⟨y,hy,he⟩ := hx i
    exact ⟨y,hy,he.symm⟩
  | neg e ih =>
    obtain ⟨y,hy,he⟩ := ih hd
    exact ⟨y,hy,by rw [val,val,he]⟩
  | conj e f _ _ | disj e f _ _ => rw [D] at hd; omega

theorem Reads.all_leaves {ι : Type} (hn : n ≤ 2^T) {F : ι → Bits n → Prop}
    (hf : ∀ i, Reads 0 (F i)) : Reads T (fun x => ∀ i, F i x) := by
  let S (x : Bits n) := ∀ i, F i x
  by_cases hs : ∃ y, S y
  · apply (Reads.mask hn (fun i b => ∃ y, S y ∧ y i = b)).congr
    intro x
    constructor
    · intro hx i
      obtain ⟨e,hd,hv⟩ := hf i
      obtain ⟨y,hy,he⟩ := leaf_agree S hs x hx e hd
      exact (hv x).mp (he.trans ((hv y).mpr (hy i)))
    · exact fun h i => ⟨x,h,rfl⟩
  · exact (Reads.constant False).congr (fun x => ⟨False.elim,fun h => hs ⟨x,h⟩⟩)

theorem bits_ext (a b : Nat) (h : ∀ j, bit a j = bit b j) : a = b := by
  have hd := congrArg (fun g => digits g (a+b)) (funext h)
  have hp := Hierarchy.linear (a+b)
  change digits (bit a) (a+b) = digits (bit b) (a+b) at hd
  rwa [digits_bit,digits_bit,Nat.mod_eq_of_lt (show a < 2^(a+b) by omega),
    Nat.mod_eq_of_lt (show b < 2^(a+b) by omega)] at hd

theorem Raw.eq_const (hu : Raw u) (hn : n ≤ 2^T) (c : Nat) :
    Reads T (fun x => u x = c) := by
  apply (Reads.all_leaves hn (F:=fun j x => bit (u x) j = bit c j)
    (fun j => Reads.bit_eq (f:=fun x => bit (u x) j) (hu j) (bit c j))).congr
  exact fun x => ⟨bits_ext _ _,fun h j => by rw [h]⟩

theorem Raw.high_zero (hu : Raw u) (hn : n ≤ 2^T) (L : Nat) :
    Reads T (fun x => u x / 2^L = 0) := (hu.div L).eq_const hn 0

theorem Raw.lt_pow (hu : Raw u) (hn : n ≤ 2^T) (L : Nat) :
    Reads T (fun x => u x < 2^L) := by
  apply (hu.high_zero hn L).congr
  intro x
  exact ⟨fun e => by
    have h := Nat.mod_add_div (u x) (2^L)
    rw [e,Nat.mul_zero,Nat.add_zero] at h
    exact h ▸ Nat.mod_lt (u x) (Nat.two_pow_pos L), Nat.div_eq_of_lt⟩

/-- Between two distinct natural numbers some truncation differs by
    exactly one. Each truncation can be compared with a constant. -/
theorem dyadic_gap {a b : Nat} (h : a < b) (hb : b < 2^n) :
    ∃ j : Fin n, a / 2^j.val + 1 = b / 2^j.val := by
  induction n generalizing a b with
  | zero => simp at hb; omega
  | succ n ih =>
    by_cases ht : a+1 = b
    · exact ⟨0,by simpa using ht⟩
    rw [Nat.pow_succ] at hb
    obtain ⟨j,hj⟩ := ih (a:=a/2) (b:=b/2) (by omega) (by omega)
    refine ⟨j.succ,?_⟩
    rw [Fin.val_succ,Nat.pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    exact hj

theorem Raw.lt_const (hu : Raw u) (hn : n ≤ 2^T) {c : Nat} (hc : c ≤ 2^n) :
    Reads (2*T) (fun x => u x < c) := by
  by_cases he : c = 2^n
  · subst c; exact (hu.lt_pow hn n).raise (by omega)
  have hp (j : Fin n) : Reads T (fun x => u x / 2^j.val + 1 = c / 2^j.val) := by
    by_cases hz : c / 2^j.val = 0
    · exact (Reads.constant False).congr (fun x => by simp [hz])
    · have hh (a b : Nat) (hb : b ≠ 0) : a = b-1 ↔ a+1 = b := by omega
      exact ((hu.div j.val).eq_const hn (c / 2^j.val - 1)).congr (fun x => hh _ _ hz)
  apply ((Reads.existsFin hn hp).raise (show T+T ≤ 2*T by omega)).congr
  intro x
  constructor
  · rintro ⟨j,hj⟩
    apply Nat.lt_of_not_le
    intro h
    have h' : c / 2^j.val ≤ u x / 2^j.val := Nat.div_le_div_right h
    exact Nat.not_succ_le_self _ (hj.symm ▸ h')
  · exact fun h => dyadic_gap h (by omega)

theorem Raw.bound (hu : Raw u) (hn : n ≤ 2^T) (hfit : ∀ x, u x < 2^n) (c : Nat) :
    Reads (2*T) (fun x => u x < c) := by
  by_cases hc : c ≤ 2^n
  · exact hu.lt_const hn hc
  · exact (Reads.constant True).congr (fun x => ⟨fun _ => Nat.lt_trans (hfit x)
      (Nat.lt_of_not_le hc),fun _ => trivial⟩)


#check leaf_agree
#print axioms leaf_agree
#check Reads.all_leaves
#print axioms Reads.all_leaves
#check bits_ext
#print axioms bits_ext
#check Raw.eq_const
#print axioms Raw.eq_const
#check Raw.high_zero
#print axioms Raw.high_zero
#check Raw.lt_pow
#print axioms Raw.lt_pow
#check dyadic_gap
#print axioms dyadic_gap
#check Raw.lt_const
#print axioms Raw.lt_const
#check Raw.bound
#print axioms Raw.bound
end ReturnFocus.D300Formula

namespace ReturnFocus.D300Digits
open Formula (Bits)
open D300Formula (Reads Raw signed)
open D300Cert (Within)
open D300 (Root scanWidth)
variable {p a t T n : Nat} {R S : Bits n → Prop} {u v w z : Bits n → Nat}

theorem two_long (hr : Root p a t T) : 2*T ≤ 6+4*t := by
  have hx := hr.bounds.2.2.2.2
  have ht : 3 ≤ t := by
    have hu := hr.short.1
    unfold scanWidth at hu
    by_cases hm : t ≤ 2
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      omega
    omega
  omega

def Short (R : Bits n → Prop) (p : Nat) (u : Bits n → Nat) : Prop :=
  Raw u ∧ ∀ x, R x → u x < 2^(scanWidth p)

theorem Short.mono (hu : Short R p u) (hs : ∀ x, S x → R x) : Short S p u :=
  ⟨hu.1,fun x hx => hu.2 x (hs x hx)⟩

theorem Short.zero : Short R p (fun _ => 0) :=
  ⟨Raw.constant _,fun _ _ => Nat.two_pow_pos _⟩

theorem Short.const {c : Nat} (hc : c < 2^(scanWidth p)) : Short R p (fun _ => c) :=
  ⟨Raw.constant _,fun _ _ => hc⟩

theorem Short.div (hu : Short R p u) (j : Nat) : Short R p (fun x => u x / 2^j) :=
  ⟨hu.1.div _,fun x hx => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hu.2 x hx)⟩

theorem Short.mod (hu : Short R p u) (j : Nat) : Short R p (fun x => u x % 2^j) :=
  ⟨hu.1.mod _,fun x hx => Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hu.2 x hx)⟩

theorem Short.mul (hu : Short R p u) (j : Nat)
    (h : ∀ x, R x → u x * 2^j < 2^(scanWidth p)) : Short R p (fun x => u x * 2^j) :=
  ⟨hu.1.mul _,h⟩

def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d

theorem four_all {α : Type} {P : α → Prop} {a b c d : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (i : Fin 4) : P (four a b c d i) := by
  unfold four
  split <;> assumption

theorem lt4 (hr : Root p a t T)
    (hu : Short R p u) (hv : Short R p v) (hw : Short R p w) (hz : Short R p z)
    (su sv sw sz : Bool) (C : Int) :
    Within R (6+4*t) (fun x =>
      signed su (u x) + signed sv (v x) + signed sw (w x) + signed sz (z x) + C < 0) := by
  have hf (i) : Short R p (four u v w z i) := four_all hu hv hw hz i
  obtain ⟨e,hd,he⟩ := D300Formula.signed4_on hr.short.1 R (four u v w z)
    (fun x hx i => (hf i).2 x hx) (fun i => (hf i).1) (four su sv sw sz) C
  exact ⟨fun x => Formula.val x e = true,⟨e,hd,fun _ => Iff.rfl⟩,he⟩

theorem le4 (hr : Root p a t T)
    (hu : Short R p u) (hv : Short R p v) (hw : Short R p w) (hz : Short R p z)
    (su sv sw sz : Bool) (C : Int) :
    Within R (6+4*t) (fun x =>
      signed su (u x) + signed sv (v x) + signed sw (w x) + signed sz (z x) + C ≤ 0) :=
  (lt4 hr hu hv hw hz su sv sw sz (C-1)).congr (fun _ _ => by omega)

theorem eq4 (hr : Root p a t T)
    (hu : Short R p u) (hv : Short R p v) (hw : Short R p w) (hz : Short R p z)
    (su sv sw sz : Bool) (C : Int) :
    Within R (7+4*t) (fun x =>
      signed su (u x) + signed sv (v x) + signed sw (w x) + signed sz (z x) + C = 0) := by
  have h1 := le4 hr hu hv hw hz su sv sw sz C
  have h2 := lt4 hr hu hv hw hz su sv sw sz C
  apply ((h1.and h2.neg).raise (show 6+4*t+1 ≤ 7+4*t by omega)).congr
  intro x _
  omega

theorem Short.lt (hu : Short R p u) (hv : Short R p v) (hr : Root p a t T) :
    Within R (6+4*t) (fun x => u x < v x) := by
  apply (lt4 hr hu hv Short.zero Short.zero false true false false 0).congr
  intro x _
  simp only [signed,Bool.false_eq_true,↓reduceIte]
  omega

theorem Short.le (hu : Short R p u) (hv : Short R p v) (hr : Root p a t T) :
    Within R (6+4*t) (fun x => u x ≤ v x) :=
  (hv.lt hu hr).neg.congr (fun _ _ => Nat.not_lt)

theorem Short.eq (hu : Short R p u) (hv : Short R p v) (hr : Root p a t T) :
    Within R (7+4*t) (fun x => u x = v x) := by
  apply (eq4 hr hu hv Short.zero Short.zero false true false false 0).congr
  intro x _
  simp only [signed,Bool.false_eq_true,↓reduceIte]
  omega

theorem Short.lt_const (hu : Short R p u) (hr : Root p a t T) (c : Nat) :
    Within R (6+4*t) (fun x => u x < c) := by
  apply (lt4 hr hu Short.zero Short.zero Short.zero false false false false (-(c : Int))).congr
  intro x _
  simp only [signed,Bool.false_eq_true,↓reduceIte]
  omega

theorem Short.le_const (hu : Short R p u) (hr : Root p a t T) (c : Nat) :
    Within R (6+4*t) (fun x => u x ≤ c) :=
  (hu.lt_const hr (c+1)).congr (fun _ _ => Nat.lt_succ_iff)

theorem Short.eq_const (hu : Short R p u) (hr : Root p a t T) (c : Nat) :
    Within R (7+4*t) (fun x => u x = c) := by
  apply (eq4 hr hu Short.zero Short.zero Short.zero false false false false (-(c : Int))).congr
  intro x _
  simp only [signed,Bool.false_eq_true,↓reduceIte]
  omega

#check two_long
#print axioms two_long
#check Short.mono
#print axioms Short.mono
#check Short.zero
#print axioms Short.zero
#check Short.const
#print axioms Short.const
#check Short.div
#print axioms Short.div
#check Short.mod
#print axioms Short.mod
#check Short.mul
#print axioms Short.mul
#check four_all
#print axioms four_all
#check lt4
#print axioms lt4
#check le4
#print axioms le4
#check eq4
#print axioms eq4
#check Short.lt
#print axioms Short.lt
#check Short.le
#print axioms Short.le
#check Short.eq
#print axioms Short.eq
#check Short.lt_const
#print axioms Short.lt_const
#check Short.le_const
#print axioms Short.le_const
#check Short.eq_const
#print axioms Short.eq_const
end ReturnFocus.D300Digits
