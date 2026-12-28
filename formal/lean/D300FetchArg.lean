import D300Within
import AlignedRoute

namespace ReturnFocus.D300Fetch
open Formula (Bits)
open Locality (Pin)
open D300Cert (Within)
open Route (Pos site)
open AlignedRoute (stride)

variable {n p r h k : Nat} {R S : Bits n → Prop} {z : Bits n → Nat}
  {i j : Bits n → Fin (Route.n p r)}

/-- Physical endpoint of the visit. A port is addressed directly. -/
def pin : Pos p r → Pin
  | .y v => .y v
  | .cell _ b => if b then .hi else .lo
  | .tape _ => .head

/-- Number of mirror pairs to the endpoint, zero for a port. -/
def dist : Pos p r → Nat
  | .y _ => 0
  | .cell u _ => u.val
  | .tape u => u.val

/-- A single wire. The two numerical tests only need to be right after
    conditioning on the endpoint, including its face or port number. -/
structure Arg (R : Bits n → Prop) (h : Nat) (z : Bits n → Nat)
    (i : Bits n → Fin (Route.n p r)) : Prop where
  eqPin : ∀ v, Within R h (fun x => pin (site p r (i x)) = v)
  hit : ∀ v, Within (fun x => R x ∧ pin (site p r (i x)) = v) h
    (fun x => z x % stride p = 2 * dist (site p r (i x)))
  span : ∀ v, Within (fun x => R x ∧ pin (site p r (i x)) = v) h
    (fun x => z x % stride p < 4 * dist (site p r (i x)) + 1)

theorem Arg.mono (a : Arg R h z i) (e : ∀ x, S x → R x) : Arg S h z i :=
  ⟨fun v => (a.eqPin v).mono e,
   fun v => (a.hit v).mono (fun x hx => ⟨e x hx.1,hx.2⟩),
   fun v => (a.span v).mono (fun x hx => ⟨e x hx.1,hx.2⟩)⟩

theorem Arg.raise (a : Arg R h z i) (e : h ≤ k) : Arg R k z i :=
  ⟨fun v => (a.eqPin v).raise e,
   fun v => (a.hit v).raise e,
   fun v => (a.span v).raise e⟩

theorem Arg.congr (a : Arg R h z i) (e : ∀ x, R x → i x = j x) : Arg R h z j := by
  refine ⟨fun v => (a.eqPin v).congr (fun x hx => by rw [e x hx]),?_,?_⟩
  · intro v
    apply Within.congr (Within.mono (a.hit v) ?_)
    · exact fun x hx => by rw [e x hx.1]
    · exact fun x hx => ⟨hx.1,by rw [e x hx.1]; exact hx.2⟩
  · intro v
    apply Within.congr (Within.mono (a.span v) ?_)
    · exact fun x hx => by rw [e x hx.1]
    · exact fun x hx => ⟨hx.1,by rw [e x hx.1]; exact hx.2⟩

#check Arg
#check Arg.mk
#print axioms Arg.mono
#print axioms Arg.raise
#print axioms Arg.congr
end ReturnFocus.D300Fetch
