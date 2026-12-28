import U11FetchLookup
import U11PinFetch

/- A fixed abstract gate, installed on address-dependent wires. The
   candidate alphabet is common to all placements and all gate tags. -/
namespace ReturnFocus.U11Fetch
open Formula (Bits)
open Locality (Op)
open U11Cert (Within LocalCover)
open U11Formula (Raw)
open U11Pin (Fetch)
open Route (site central)
open AlignedRoute (lookup)

variable {p r h n t a T : Nat} {R : Bits n → Prop} {z : Bits n → Nat} {α : Type}

/-- A single test per non-idle physical operation. Validity is required
    only on the domain in which this table entry is used. -/
theorem detect (hn : n ≤ 2^h) (hz : Raw z) (q : Option (Borrow.Gate α))
    (f : Bits n → α → Fin (Route.n p r))
    (hf : ∀ u, Arg R h z (fun x => f x u))
    (hv : ∀ x, R x → ∀ b ∈ q.map (CarryLeaf.rename (f x)), b.Valid)
    (g : Op) (hg : g ≠ .nop) :
    Within R (h+9) (fun x => lookup p r (q.map (CarryLeaf.rename (f x))) (z x) = g) := by
  cases q with
  | none => exact .constant (Op.nop = g)
  | some q =>
    have valid (x) (hx : R x) :
        (Route.rename (site p r) (CarryLeaf.rename (f x) q)).Valid :=
      Route.site_valid _ _ _ (hv x hx _ rfl)
    have src (u : α) := (hf u).source hz
    simp only [Option.map_some,lookup_eq]
    cases q with
    | neg i =>
      exact mux_read p hz hn _ _ _ (central (.neg 0)) _ hg
        ((src i).read 0 g hg) (.constant (Op.nop = g)) (.constant (Op.nop = g))
    | cx a i =>
      have one := (src i).next (src a) 0 (fun x hx => Ne.symm (valid x hx))
      exact mux_read p hz hn _ _ _ (central (.cx 1 0)) _ hg
        ((src i).read 0 g hg) (one.read 1 g hg) (.constant (Op.nop = g))
    | ccx a b i =>
      have one := (src i).next (src a) 0 (fun x hx => Ne.symm (valid x hx).2.1)
      have other := (src i).next (src b) 0 (fun x hx => Ne.symm (valid x hx).2.2)
      have two := one.next other 1 (fun x hx => Route.ex_ne _ _ (valid x hx).1)
      exact mux_read p hz hn _ _ _ (central (.ccx 1 2 0)) _ hg
        ((src i).read 0 g hg) (one.read 1 g hg) (two.read 2 g hg)

/-- Only the raw bits of the slot address are used. There is no width
    restriction on its numerical value. The comparison formulas in
    Arg may be restricted to a smaller domain. -/
theorem fetch (hn : n ≤ 2^(9+U11Formula.g t)) (hz : Raw z) : Fetch p r t 8 R z := by
  intro S α _ hs q f hf hv
  apply LocalCover.terminal candidates (by rw [count]; decide)
  · exact fun _ _ h _ => lookup_mem _ _ h
  · intro g _ hg _
    have hd := (detect hn hz q f hf hv g hg).raise (show 9+U11Formula.g t+9 ≤ 18+U11Formula.g t by omega)
    exact (hd.close hs).raise (by omega)

theorem of_root (ho : D300.Root p a t T) {R : Bits (Hierarchy.s a) → Prop}
    {z : Bits (Hierarchy.s a) → Nat} (hz : Raw z) : Fetch p r t 8 R z := by
  have hT := U11Digits.two_long ho
  have hn : Hierarchy.s a ≤ 2^(9+U11Formula.g t) :=
    Nat.le_trans ho.long.1 (Nat.pow_le_pow_right (by decide) (by omega))
  exact @fetch p r _ t R z hn hz

#check detect
#check fetch
#check of_root
#print axioms detect
#print axioms fetch
#print axioms of_root
end ReturnFocus.U11Fetch
