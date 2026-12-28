import D300PartitionIndex
import D300Short

namespace ReturnFocus.D300Part
open Locality (Op)
open Formula (Bits)
open D300Word
open D300Cert (LocalCover Within)
open D300Formula (Reads Raw)
open D300Digits (Short)
open D300 (Root scanWidth)
open Hierarchy (s)
open ShearScan (sOf qOf iOf pathOf zOf)
variable {p r n a t T K : Nat}

theorem narrow (hp : 20 ≤ p) (hr : r < 10*3^p) :
    Route.n p r < 2^(scanWidth p-2) ∧ 3^p < 2^(scanWidth p-2) ∧ depth p r ≤ scanWidth p-2 := by
  have hm := power_bound p
  have hg := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 5 ≤ p)
  have eb : Route.n p r < 2^(scanWidth p-2) := by
    rw [(positions p r).1,scanWidth,show (7*p+3)/4+10-2=(7*p+3)/4+8 by omega,Nat.pow_add]
    omega
  exact ⟨eb,by have := (positions p r).1; omega,(depth_exact _ _ _).mpr (Nat.le_of_lt eb)⟩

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

theorem room_cut (ha : Root p a t T) :
    L p+1 ≤ 2^(s a) ∧ L p ≤ 2^(s a) := by
  have e := Nat.lt_of_lt_of_le (poly ha.size)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (root_digits ha).2.2.2)
  have h := cells p
  omega

def valid (R : Bits n → Prop) (k : Kind) (p h : Nat)
    (c j y : Bits n → Nat) (x : Bits n) :=
  R x ∧ ok k p h (c x) (j x) (y x)

theorem valid_read (ha : Root p a t T) {R : Bits (s a) → Prop} (hR : Reads (6+4*t) R)
    (k : Kind) (h : Nat) {c j y : Bits (s a) → Nat} (hc : Raw c) (hj : Raw j) (hy : Raw y) :
    Reads (8+4*t) (valid R k p h c j y) := by
  have bc := (hc.lt_const ha.long.1 (room_cut ha).1).raise (root_digits ha).2.1
  have bj := (hj.lt_const ha.long.1 (room_cut ha).2).raise (root_digits ha).2.1
  have bo := (on_read hy k p h).raise (Nat.zero_le (6+4*t))
  apply (((hR.and bc).and (bj.and bo)).raise (show 6+4*t+1+1 ≤ 8+4*t by omega)).congr
  intro x
  simp only [valid,ok,and_assoc]

def grp (R : Bits n → Prop) (k : Kind) (p h : Nat)
    (c j y : Bits n → Nat) (b : Bool) (q : Fin 8) (wd ws : Bool) (x : Bits n) :=
  (((valid R k p h c j y x ∧ bit k p h (j x) (y x) = b) ∧
    qOf p h (y x) = q.val) ∧ destWrap (c x) (j x) = wd) ∧ srcWrap (c x) (j x) = ws

theorem grp_read (ha : Root p a t T) {R : Bits (s a) → Prop} (hR : Reads (6+4*t) R)
    (k : Kind) (h : Nat) {c j y : Bits (s a) → Nat} (hc : Raw c) (hj : Raw j) (hy : Raw y)
    (b : Bool) (q : Fin 8) (wd ws : Bool) :
    Reads (10+4*t) (grp R k p h c j y b q wd ws) := by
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
  have d : Within A (6+4*t) (fun x => c x < j x + 1) :=
    (hcs.le hjs ha).congr (fun _ _ => Nat.lt_succ_iff.symm)
  have e := (read_decision d wd).and (read_decision (hcs.lt hjs ha) ws)
  have hq : Raw (fun x => qOf p h (y x)) := (hy.div _).mod _
  have test := ((bit_read hy hj k p h b).raise (Nat.zero_le (6+4*t))).and
    ((hq.eq_const ha.long.1 q.val).raise (root_digits ha).1)
  have both := (Within.ofReads test).and e
  apply ((both.close hA).raise (show max (8+4*t) (6+4*t+1+1)+1 ≤ 10+4*t by omega)).congr
  intro x
  simp only [A,grp,and_assoc,destWrap,srcWrap]

def area (p r : Nat) (y : Nat) := pathOf p (depth p r) y

def moving (hp : 20 ≤ p) (k : Kind) (b : Bool) (c j : Nat) :=
  action k b (asFin (Nat.succ_pos _) c) (asFin (positive hp) j)

def openGate (hp : 20 ≤ p) (hr : r < 10*3^p) (k : Kind) (b : Bool)
    (v : Guard.Frame Carry.Four) (c j y : Nat) :=
  let h := depth p r
  let u := area p r y
  shearGate hp hr (GuardScan.applyPerm v (perm h u)) (iOf p y)
    (moving hp k b c j) (length k b p c) (pred h u) (zOf p y)

theorem command_eq (hp : 20 ≤ p) (hr : r < 10*3^p) (k : Kind)
    {c j y : Nat} (b : Bool) (q : Fin 8)
    (ok' : ok k p (depth p r) c j y)
    (hb : bit k p (depth p r) j y = b) (hq : qOf p (depth p r) y = q.val) :
    command hp hr k (depth p r) c j y =
      match (ShearGate.frames b)[q.val]? with
      | none => .nop
      | some v => openGate hp hr k b v c j y := by
  obtain ⟨hc,hj,ho⟩ := ok'
  rw [command,dite_eq_left hc,dite_eq_left hj,shear_eq hp hr k _ _ _ _ ho]
  dsimp only
  rw [hb,hq]
  cases (ShearGate.frames b)[q.val]? with
  | none => rfl
  | some v => simp only [openGate,moving,asFin_eq _ hc,asFin_eq _ hj]; rfl

theorem pulse (ha : Root p a t T) (hr : r < 10*3^p) {R : Bits (s a) → Prop}
    (hR : Reads (6+4*t) R) (k : Kind) {c j y : Bits (s a) → Nat}
    (hc : Raw c) (hj : Raw j) (hy : Raw y)
    (sub : ∀ (b wd ws : Bool) (v : Guard.Frame Carry.Four) (S : Bits (s a) → Prop),
      Reads (10+4*t) S →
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
  have read : Reads (10+4*t) S := grp_read ha hR k _ hc hj hy _ _ _ _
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
end ReturnFocus.D300Part
