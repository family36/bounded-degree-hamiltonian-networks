import U11LocationVisit
import ShearIndex
import D300Location

/- Endpoints for wires numbered in significance order and for both
   planes of a cell. Only the last low bit is outside its usual range. -/
namespace ReturnFocus.U11Location
open Formula (Bits)
open D300 (Root)
open U11Formula (Raw)
open U11Cert (Within)
open U11Fetch (Arg pin dist)
open AlignedRoute (stride)
open Locality (Pin)
open Route (site)
variable {p r a n t T : Nat} {R : Bits n → Prop} {z : Bits n → Nat}
  {i : Bits n → Fin (Route.n p r)}

export D300Location (lastLow base belongs pin_eq dist_before dist_end)

theorem eqPin (h : Root p a t T) (hi : Affine R p (fun x => (i x).val)) (v : Pin) :
    Within R (9+U11Formula.g t) (fun x => pin (site p r (i x)) = v) := by
  have interval (c d : Nat) : Within R (7+U11Formula.g t) (fun x => c ≤ (i x).val ∧ (i x).val < d) :=
    (((Affine.const c).le hi h).and (hi.lt_const h d)).raise (by omega)
  suffices k : Within R (8+U11Formula.g t) (fun x => belongs p r (i x).val v) from
    (k.raise (show 8+U11Formula.g t ≤ 9+U11Formula.g t by omega)).congr (fun x _ => (pin_eq (i x) v).symm)
  cases v with
  | y u => exact (hi.eq_const h u.val).raise (by omega)
  | head => exact (interval 64 (64+r)).raise (by omega)
  | hi => exact (interval (64+r+(3^p-1)) (lastLow p r)).raise (by omega)
  | lo =>
    exact ((interval (64+r) (64+r+(3^p-1))).or (hi.eq_const h (lastLow p r))).raise
      (by omega)

theorem site_visit (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    (hi : Affine R p (fun x => (i x).val)) (v : Pin) (b : Bool) :
    Within (fun x => R x ∧ pin (site p r (i x)) = v) (9+U11Formula.g t)
      (fun x => Visit b (z x % stride p) (dist (site p r (i x)))) := by
  let S := fun x => R x ∧ pin (site p r (i x)) = v
  have hj : Affine S p (fun x => (i x).val) := hi.mono (fun _ hx => hx.1)
  apply visit_split h hn hz (hj.lt_const h (lastLow p r)) _ _
    (fun _ _ => distance_bound hr _) b
  · apply (hj.mono (fun _ hx => hx.1)).shift (-(base p r v : Int))
    intro x hx
    have eq := dist_before (i x) hx.2
    rw [hx.1.2] at eq
    omega
  · exact (Affine.const (3^p-1)).congr (fun x hx => (dist_end (i x) hx.2).symm)

theorem arg_site (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    (hi : Affine R p (fun x => (i x).val)) : Arg R (9+U11Formula.g t) z i :=
  ⟨eqPin h hi,fun v => site_visit h hr hn hz hi v true,
    fun v => site_visit h hr hn hz hi v false⟩

theorem arg_const (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    (j : Fin (Route.n p r)) : Arg R (9+U11Formula.g t) z (fun _ => j) :=
  arg_site h hr hn hz (Affine.const j.val)

export D300Location (low_endpoint high_endpoint)

theorem arg_low (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    {j : Bits n → BeforeAfter.Site (3^p-1)} (hj : Affine R p (fun x => (j x).val)) :
    Arg R (9+U11Formula.g t) z (fun x => ShearGate.low (64+r) (j x)) :=
  arg_known h hr hn hz .lo (fun x _ => (low_endpoint r (j x)).1)
    (hj.congr (fun x _ => (low_endpoint r (j x)).2.symm))

theorem arg_high (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    {j : Bits n → BeforeAfter.Site (3^p-1)} (hj : Affine R p (fun x => (j x).val)) :
    Arg R (9+U11Formula.g t) z (fun x => ShearGate.high (64+r) (j x)) :=
  arg_known h hr hn hz .hi (fun x _ => (high_endpoint r (j x)).1)
    (hj.congr (fun x _ => (high_endpoint r (j x)).2.symm))

#check arg_site
#check arg_const
#check arg_low
#check arg_high
#print axioms pin_eq
#print axioms dist_before
#print axioms dist_end
#print axioms eqPin
#print axioms site_visit
#print axioms arg_site
#print axioms arg_const
#print axioms low_endpoint
#print axioms high_endpoint
#print axioms arg_low
#print axioms arg_high
end ReturnFocus.U11Location
