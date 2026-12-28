import U11Cert
import U11FetchArg

namespace ReturnFocus.U11Pin
open Formula (Bits)
open U11Cert (LocalCover)
open U11Formula (Reads)
open U11Fetch (Arg)
variable {n p r t k : Nat} {R S : Bits n → Prop} {z : Bits n → Nat}

/-- A fixed local table entry with moving wire indices.
    The entry is valid on the selected part of the domain. -/
def Fetch (p r t k : Nat) (R : Bits n → Prop) (z : Bits n → Nat) : Prop :=
  ∀ {S : Bits n → Prop} {α : Type}, (∀ x, S x → R x) → Reads (18+U11Formula.g t) S →
    ∀ (q : Option (Borrow.Gate α)) (f : Bits n → α → Fin (Route.n p r)),
    (∀ u, Arg S (9+U11Formula.g t) z (fun x => f x u)) →
    (∀ x, S x → ∀ g ∈ q.map (CarryLeaf.rename (f x)), g.Valid) →
    LocalCover t k S (fun x => AlignedRoute.lookup p r (q.map (CarryLeaf.rename (f x))) (z x))

theorem Fetch.mono (h : Fetch p r t k R z) (hS : ∀ x, S x → R x) : Fetch p r t k S z :=
  fun e => h (fun x hx => hS x (e x hx))

#check Fetch
#print axioms Fetch.mono
end ReturnFocus.U11Pin
