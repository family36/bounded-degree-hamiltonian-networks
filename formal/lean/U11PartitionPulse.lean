import U11PartitionIndex
import U11Short
import D300PartitionPulse

namespace ReturnFocus.U11Part
open Locality (Op)
open Formula (Bits)
open D300Word
open U11Cert (LocalCover Within)
open U11Formula (Reads Raw)
open U11Digits (Short)
open D300 (Root scanWidth)
open Hierarchy (s)
open ShearScan (sOf qOf iOf pathOf zOf)
variable {p r n a t T K : Nat}

export D300Part (narrow)

theorem on_read {y : Bits n → Nat} (hy : Raw y) (k : Kind) (p h : Nat) :
    Reads 0 (fun x => on k p h (y x)) := by
  have e : Reads 0 (fun x => sOf p h (y x) = false) :=
    Reads.bit_eq (f:=fun x => sOf p h (y x)) (hy _) _
  cases k with
  | cut => exact (Reads.constant True).congr (fun _ => ⟨fun _ => .inl rfl,fun _ => trivial⟩)
  | fan | back => exact e.congr (fun _ => ⟨Or.inr,fun z => z.resolve_left (by decide)⟩)

theorem bit_read {y j : Bits n → Nat} (hy : Raw y) (hj : Raw j)
    (k : Kind) (p h : Nat) (b : Bool) :
    Reads 0 (fun x => bit k p h (j x) (y x) = b) := by
  apply Reads.bit_eq
  cases k with
  | cut => exact hy _
  | fan => exact hj _
  | back => exact Reads.constant (false = true)

theorem read_decision {R F : Bits n → Prop} {u : Nat} [DecidablePred F]
    (w : Within R u F) (b : Bool) :
    Within R u (fun x => decide (F x) = b) := by
  cases b with
  | true => exact w.congr (fun _ _ => by simp)
  | false => exact w.neg.congr (fun _ _ => by simp)

export D300Part (room_cut valid)

theorem valid_read (ha : Root p a t T) {R : Bits (s a) → Prop} (hR : Reads (6+U11Formula.g t) R)
    (k : Kind) (h : Nat) {c j y : Bits (s a) → Nat} (hc : Raw c) (hj : Raw j) (hy : Raw y) :
    Reads (8+U11Formula.g t) (valid R k p h c j y) := by
  have bc := (hc.lt_const ha.long.1 (room_cut ha).1).raise (root_digits ha).2.1
  have bj := (hj.lt_const ha.long.1 (room_cut ha).2).raise (root_digits ha).2.1
  have bo := (on_read hy k p h).raise (Nat.zero_le (6+U11Formula.g t))
  apply (((hR.and bc).and (bj.and bo)).raise (show 6+U11Formula.g t+1+1 ≤ 8+U11Formula.g t by omega)).congr
  intro x
  simp only [valid,ok,and_assoc]

export D300Part (grp)

theorem grp_read (ha : Root p a t T) {R : Bits (s a) → Prop} (hR : Reads (6+U11Formula.g t) R)
    (k : Kind) (h : Nat) {c j y : Bits (s a) → Nat} (hc : Raw c) (hj : Raw j) (hy : Raw y)
    (b : Bool) (q : Fin 8) (wd ws : Bool) :
    Reads (10+U11Formula.g t) (grp R k p h c j y b q wd ws) := by
  let A := valid R k p h c j y
  have hA := valid_read ha hR k h hc hj hy
  have hcs : Short A p c := ⟨hc,fun x hx => by
    have hl := hx.2.1
    rw [cells] at hl; exact Nat.lt_trans hl (poly ha.size)⟩
  have hjs : Short A p j := ⟨hj,fun x hx => by
    have hl := hx.2.2.1
    have hm := cells p
    have h3 := poly ha.size
    omega⟩
  have d : Within A (6+U11Formula.g t) (fun x => c x < j x + 1) :=
    (hcs.le hjs ha).congr (fun _ _ => Nat.lt_succ_iff.symm)
  have e := (read_decision d wd).and (read_decision (hcs.lt hjs ha) ws)
  have hq : Raw (fun x => qOf p h (y x)) := (hy.div _).mod _
  have test := ((bit_read hy hj k p h b).raise (Nat.zero_le (6+U11Formula.g t))).and
    ((hq.eq_const ha.long.1 q.val).raise (root_digits ha).1)
  have both := (Within.ofReads test).and e
  apply ((both.close hA).raise (show max (8+U11Formula.g t) (6+U11Formula.g t+1+1)+1 ≤ 10+U11Formula.g t by omega)).congr
  intro x
  simp only [A,grp,and_assoc,destWrap,srcWrap]

export D300Part (area moving openGate command_eq)

theorem pulse (ha : Root p a t T) (hr : r < 10*3^p) {R : Bits (s a) → Prop}
    (hR : Reads (6+U11Formula.g t) R) (k : Kind) {c j y : Bits (s a) → Nat}
    (hc : Raw c) (hj : Raw j) (hy : Raw y)
    (sub : ∀ (b wd ws : Bool) (v : Guard.Frame Carry.Four) (S : Bits (s a) → Prop),
      Reads (10+U11Formula.g t) S →
      (∀ x, S x → c x < L p+1) → (∀ x, S x → j x < L p) →
      (∀ x, S x → destWrap (c x) (j x) = wd) → (∀ x, S x → srcWrap (c x) (j x) = ws) →
      LocalCover t K S (fun x => openGate ha.size hr k b v (c x) (j x) (y x))) :
    LocalCover t (1+ (3+ (1+ (1+K)))) R
      (fun x => command ha.size hr k (depth p r) (c x) (j x) (y x)) := by
  let h := depth p r
  let f (x : Bits (s a)) := command ha.size hr k h (c x) (j x) (y x)
  have ident (x) (_ : R x) (he : ¬ ok k p h (c x) (j x) (y x)) :
      f x = .nop ∨ f x = .ring := Or.inl (command_idle _ _ _ _ _ _ _ he)
  refine LocalCover.restrict ?_ ident
  refine LocalCover.bool (fun x => bit k p h (j x) (y x)) ?_
  intro b
  let qf (x : Bits (s a)) : Fin 8 := ⟨qOf p h (y x),Nat.mod_lt _ (by decide)⟩
  refine LocalCover.fin qf (by decide : 8 ≤ 2^3) ?_
  intro q
  refine LocalCover.bool (fun x => destWrap (c x) (j x)) ?_
  intro wd
  refine LocalCover.bool (fun x => srcWrap (c x) (j x)) ?_
  intro ws
  let S := grp R k p h c j y b q wd ws
  have read : Reads (10+U11Formula.g t) S := grp_read ha hR k _ hc hj hy _ _ _ _
  have aux : LocalCover t K S f := by
    have eq (x) (hx : S x) := command_eq ha.size hr k b q hx.1.1.1.1.2 hx.1.1.1.2 hx.1.1.2
    cases e : (ShearGate.frames b)[q.val]? with
    | none =>
      apply LocalCover.empty
      intro x hx
      exact (eq x hx).trans (by rw [e])
    | some v =>
      refine (sub b wd ws v S read (fun _ hx => hx.1.1.1.1.2.1)
        (fun _ hx => hx.1.1.1.1.2.2.1) (fun _ hx => hx.1.2) (fun _ hx => hx.2)).congr ?_
      intro x hx
      exact ((eq x hx).trans (by rw [e])).symm
  apply aux.domain
  intro x
  simp only [S,grp,valid,qf,Fin.ext_iff]

#check pulse
#print axioms narrow
#print axioms on_read
#print axioms bit_read
#print axioms read_decision
#print axioms room_cut
#print axioms valid_read
#print axioms grp_read
#print axioms command_eq
#print axioms pulse
end ReturnFocus.U11Part
