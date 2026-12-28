import Dispatch
import FormulaMachine

/-!
Signed leaves for the first clock query. Only binary connectives count
towards D. Negations of compound expressions are pushed to the leaves
before applying the published Formula compiler.
-/
namespace ReturnFocus.D300Formula
open ClockCycle ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open _root_.ReturnFocus.Formula (Expr Bits val)
variable {n : Nat}

def D : Expr n → Nat
  | .top | .lit _ => 0
  | .neg e => D e
  | .conj e f | .disj e f => max (D e) (D f) + 1

/-- The flag requests the complement, including for arbitrary nested negation. -/
def nnf : Expr n → Bool → Expr n
  | .top, b => if b then .neg .top else .top
  | .lit i, b => if b then .neg (.lit i) else .lit i
  | .neg e, b => nnf e (!b)
  | .conj e f, b =>
      if b then .disj (nnf e b) (nnf f b) else .conj (nnf e b) (nnf f b)
  | .disj e f, b =>
      if b then .conj (nnf e b) (nnf f b) else .disj (nnf e b) (nnf f b)

theorem nnf_val (x : Bits n) (e : Expr n) (b : Bool) :
    val x (nnf e b) = if b then !(val x e) else val x e := by
  induction e generalizing b with
  | top | lit _ => cases b <;> simp [nnf,val]
  | neg e ih => cases b <;> simp [nnf,val,ih]
  | conj e f ie jf | disj e f ie jf =>
    cases b <;> cases he : val x e <;> cases hf : val x f <;>
      simp [nnf,val,ie,jf,he,hf]

/-- A signed leaf has length at most two. For a disjunction the four
    child words contribute four extra letters and the parent one more.
    The additive two on the left absorbs all five. -/
theorem nnf_size {α : Type} (v : Guard.Frame α) (e : Expr n) (b : Bool) :
    (Formula.code v (nnf e b)).length + 2 ≤ 4 * 4^(D e) := by
  induction e generalizing b v with
  | top | lit _ => cases b <;> simp [nnf,Formula.code,D]
  | neg e ih => exact ih v (!b)
  | conj e f ie jf | disj e f ie jf =>
    have he := ie (Guard.turn v Guard.leftTurn) b
    have hf := jf (Guard.turn v Guard.rightTurn) b
    have h₁ := Nat.pow_le_pow_right (show 0 < 4 by decide) (Nat.le_max_left (D e) (D f))
    have h₂ := Nat.pow_le_pow_right (show 0 < 4 by decide) (Nat.le_max_right (D e) (D f))
    rw [nnf,D,Nat.pow_succ]
    split <;> rw [Formula.code] <;>
      simp only [List.length_append,List.length_singleton] <;> omega

theorem terminal_expr (e : Expr n) (H : Nat) (h : D e ≤ H) :
    ∃ W : List Formula.Op, W.length ≤ 224 * (4*n+1) * 4^H ∧
      ∀ (m : Nat) (hn : n ≤ m+1) (x : ClockROM.Tape m) (u i j d : Bool),
      Formula.operate W (x,(u,i,j),d) =
        (x,(u ^^ val (ClockROM.front hn x) e,i,j),d) := by
  let q := Formula.query (nnf e false)
  refine ⟨Formula.compile n (Formula.lower q),?_,?_⟩
  · have hq : q.length ≤ 8 * 4^H := by
      have hl := nnf_size (Formula.half false) e false
      have hr := nnf_size (Formula.half true) e false
      have h' := Nat.pow_le_pow_right (show 0 < 4 by decide) h
      unfold q Formula.query
      rw [List.length_append]
      omega
    have hw : (Formula.lower q).length ≤ 224 * 4^H := by
      have := Formula.lower_size q
      omega
    exact Nat.le_trans (Formula.compile_size _ _) (by
      rw [Nat.mul_comm 224 (4*n+1),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hw)
  · intro m hn x u i j d
    unfold q
    rw [Formula.compile_ok hn,Formula.lower_ok,Formula.query_ok,nnf_val]
    rfl

/-- The same ordinary physical word works for every suffix, tap table,
    dye, and initial state of the dirty ports. -/
theorem compile_expr_tight (a H : Nat) (e : Expr (Hierarchy.s a)) (h : D e ≤ H) (z : Port) :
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

theorem compile_expr_300 (a H : Nat) (e : Expr (Hierarchy.s a)) (h : D e ≤ H) (z : Port) :
    ∃ w : List Op, w.length ≤ 336 * (4 * Hierarchy.s a + 1) * 4^H ∧
      (∀ u ∈ w, Ordinary u) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p k) (β : Dye)
        (i : Fin (2^(Hierarchy.s a))) (y : State b),
        Assembler.run (StepAct a sz t) β w (pack (i,y)) =
          pack (i,if val (binary i) e then toggle (CellBit sz z) y else y) := by
  obtain ⟨w,hw,ho,hx⟩ := compile_expr_tight a H e h z
  exact ⟨w,Nat.le_trans hw (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),ho,hx⟩

#check D
#check nnf_val
#print axioms nnf_val
#check nnf_size
#print axioms nnf_size
#check terminal_expr
#print axioms terminal_expr
#check compile_expr_tight
#print axioms compile_expr_tight
#check compile_expr_300
#print axioms compile_expr_300
end ReturnFocus.D300Formula
