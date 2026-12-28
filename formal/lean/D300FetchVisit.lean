import D300FetchArg
import D300Fields

/- Absolute offset and the three possible non-port endpoints. No
   comparison ever depends on the direction of the traversal. -/
namespace ReturnFocus.D300Fetch
open Formula (Bits)
open Locality (Op Pin Port)
open D300Cert (Within)
open D300Formula (Raw Reads)
open Route (Pos site reflOp)
open AlignedRoute (accessAt visitAt stride)

variable {n p r h : Nat} {R : Bits n → Prop} {z : Bits n → Nat}
  {i : Bits n → Fin (Route.n p r)}

/-- A non-idle access is either a swap with a designated endpoint
    or one of four reflections. A self-swap cannot occur. -/
theorem access_cases (u : Port) (s : Pos p r) (o : Nat) (ha : accessAt u s o ≠ .nop) :
    (∃ v : Pin, v ≠ .y u ∧ accessAt u s o = .swap (.y u) v) ∨
    ∃ d b, accessAt u s o = reflOp d b := by
  cases s with
  | y v =>
    simp only [accessAt] at ha ⊢
    split
    · exact False.elim (ha (by simp_all))
    next h =>
      split
      · exact .inl ⟨.y v,fun e => h (Pin.y.inj e).symm,rfl⟩
      · exact False.elim (ha (by simp_all))
  | cell a b =>
    simp only [accessAt,visitAt] at ha ⊢
    split
    · exact .inl ⟨_,by cases b <;> simp,rfl⟩
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact False.elim (ha (by simp_all))
  | tape a =>
    simp only [accessAt,visitAt] at ha ⊢
    split
    · exact .inl ⟨_,by simp,rfl⟩
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact False.elim (ha (by simp_all))

theorem access_swap (u : Port) (v : Pin) (hv : v ≠ .y u) (s : Pos p r) (o : Nat) :
    accessAt u s o = .swap (.y u) v ↔ pin s = v ∧ o = 2 * dist s := by
  cases s with
  | y w =>
    by_cases e : u = w
    · subst w
      simp [accessAt,pin,Ne.symm hv]
    · by_cases eo : o = 0 <;> simp [accessAt,pin,dist,e,eo]
  | cell a b | tape a =>
    simp only [accessAt,visitAt,pin,dist]
    split
    · simp_all
    · split <;> simp_all [reflOp]

def Reflects (s : Pos p r) (o : Nat) (v : Pin) (b : Bool) :=
  (pin s = v ∧ decide (o % 2 = 0) = b) ∧
    (o ≠ 2 * dist s ∧ o < 4 * dist s + 1)

theorem access_ring (u : Port) (s : Pos p r) (o : Nat) (b : Bool) :
    accessAt u s o = reflOp false b ↔ Reflects s o .lo b ∨ Reflects s o .hi b := by
  cases s with
  | y w =>
    simp only [accessAt]
    (repeat' split) <;> simp [Reflects,pin,reflOp]
  | cell a c =>
    simp only [accessAt,visitAt]
    split
    · simp_all [Reflects,dist,reflOp]
    split <;> cases c <;> simp_all [Reflects,pin,dist,reflOp]
  | tape a =>
    simp only [accessAt,visitAt]
    (repeat' split) <;> simp [Reflects,pin,reflOp]

theorem access_tape (u : Port) (s : Pos p r) (o : Nat) (b : Bool) :
    accessAt u s o = reflOp true b ↔ Reflects s o .head b := by
  cases s with
  | y w =>
    simp only [accessAt]
    (repeat' split) <;> simp [Reflects,pin,reflOp]
  | cell a c =>
    simp only [accessAt,visitAt]
    cases c <;> ((repeat' split) <;> simp [Reflects,pin,reflOp])
  | tape a =>
    simp only [accessAt,visitAt]
    split
    · simp_all [Reflects,dist,reflOp]
    split <;> simp_all [Reflects,pin,dist,reflOp]

theorem parity (hz : Raw z) (p : Nat) (b : Bool) :
    Within R h (fun x => decide (z x % stride p % 2 = 0) = b) := by
  apply Within.ofReads
  have hb := Reads.one (p:=fun x => BinaryScan.bit (z x % stride p) 0)
    (hz.mod (2*p+6) 0) (fun v => !v = b)
  apply (hb.raise (Nat.zero_le h)).congr
  intro x
  simp only [BinaryScan.bit,Nat.pow_zero,Nat.div_one]
  cases b <;> simp <;> omega

theorem Arg.reflect (a : Arg R h z i) (hz : Raw z) (v : Pin) (b : Bool) :
    Within R (h+2) (fun x => Reflects (site p r (i x)) (z x % stride p) v b) := by
  have ht := (a.hit v).neg.and (a.span v)
  exact ((a.eqPin v).and (parity hz p b)).andRight
    (ht.mono (fun _ hx => ⟨hx.1,hx.2.1⟩))

/-- What the router must be able to ask of a (possibly moved) site. -/
structure Source (R : Bits n → Prop) (h : Nat) (z : Bits n → Nat)
    (s : Bits n → Pos p r) : Prop where
  port : ∀ u, Within R h (fun x => .y u = s x)
  read : ∀ u g, g ≠ .nop → Within R (h+3)
    (fun x => accessAt u (s x) (z x % stride p) = g)

theorem Arg.source (a : Arg R h z i) (hz : Raw z) :
    Source R h z (fun x => site p r (i x)) := by
  constructor
  · intro u
    apply (a.eqPin (.y u)).congr
    intro x _
    cases site p r (i x) with
    | cell _ b => cases b <;> simp [pin]
    | y v | tape v => simp [pin,eq_comm]
  · intro u g hg
    by_cases he : ∃ s : Pos p r, ∃ o, accessAt u s o = g
    · obtain ⟨s,o,ha⟩ := he
      rcases access_cases u s o (by rw [ha]; exact hg) with ⟨v,hv,e⟩ | ⟨d,b,e⟩
      · rw [← ha,e]
        apply (((a.eqPin v).andRight (a.hit v)).raise (by omega)).congr
        exact fun x _ => (access_swap u v hv _ _).symm
      · rw [← ha,e]
        cases d
        · apply ((a.reflect hz .lo b).or (a.reflect hz .hi b)).congr
          exact fun x _ => (access_ring u _ _ b).symm
        · apply ((a.reflect hz .head b).raise (by omega)).congr
          exact fun x _ => (access_tape u _ _ b).symm
    · exact (Within.constant False).congr
        (fun x _ => ⟨False.elim,fun e => he ⟨_,_,e⟩⟩)

#check Arg.source
#print axioms access_cases
#print axioms access_swap
#print axioms access_ring
#print axioms access_tape
#print axioms parity
#print axioms Arg.reflect
#print axioms Arg.source
end ReturnFocus.D300Fetch
