import D300LocationVisit
import ShearIndex

/- Endpoints for wires numbered in significance order and for both
   planes of a cell. Only the last low bit is outside its usual range. -/
namespace ReturnFocus.D300Location
open Formula (Bits)
open D300 (Root)
open D300Formula (Raw)
open D300Cert (Within)
open D300Fetch (Arg pin dist)
open AlignedRoute (stride)
open Locality (Pin)
open Route (site)
variable {p r a n t T : Nat} {R : Bits n → Prop} {z : Bits n → Nat}
  {i : Bits n → Fin (Route.n p r)}

def lastLow (p r : Nat) := 64+r+2*(3^p-1)+1

def base (p r : Nat) : Pin → Nat
  | .y v => v.val
  | .head => 64
  | .lo => 64+r
  | .hi => 64+r+(3^p-1)

def belongs (p r j : Nat) : Pin → Prop
  | .y v => j = v.val
  | .head => 64 ≤ j ∧ j < 64+r
  | .lo => (64+r ≤ j ∧ j < 64+r+(3^p-1)) ∨ j = lastLow p r
  | .hi => 64+r+(3^p-1) ≤ j ∧ j < lastLow p r

theorem pin_eq (j : Fin (Route.n p r)) (v : Pin) :
    pin (site p r j) = v ↔ belongs p r j.val v := by
  have hj := j.isLt
  unfold Route.n Carry.size Carry.rest at hj
  cases v <;> unfold site <;> (repeat' split) <;>
    simp [pin,belongs,lastLow,Fin.ext_iff] <;> try omega
  all_goals split <;> simp <;> omega

theorem dist_before (j : Fin (Route.n p r)) (hj : j.val < lastLow p r) :
    j.val = base p r (pin (site p r j)) + dist (site p r j) := by
  unfold lastLow at hj
  unfold site
  (repeat' split) <;> simp [pin,dist,base] <;> try omega
  rw [ite_eq_left (show j.val = 64+r+2*(3^p-1) by omega)]
  change j.val = 64+r+(3^p-1)+(3^p-1)
  omega

theorem dist_end (j : Fin (Route.n p r)) (hj : ¬j.val < lastLow p r) :
    dist (site p r j) = 3^p-1 := by
  unfold lastLow at hj
  unfold site
  (repeat' split) <;> simp [dist] <;> omega

theorem eqPin (h : Root p a t T) (hi : Affine R p (fun x => (i x).val)) (v : Pin) :
    Within R (9+4*t) (fun x => pin (site p r (i x)) = v) := by
  have interval (c d : Nat) : Within R (7+4*t) (fun x => c ≤ (i x).val ∧ (i x).val < d) :=
    (((Affine.const c).le hi h).and (hi.lt_const h d)).raise (by omega)
  suffices k : Within R (8+4*t) (fun x => belongs p r (i x).val v) from
    (k.raise (show 8+4*t ≤ 9+4*t by omega)).congr (fun x _ => (pin_eq (i x) v).symm)
  cases v with
  | y u => exact (hi.eq_const h u.val).raise (by omega)
  | head => exact (interval 64 (64+r)).raise (by omega)
  | hi => exact (interval (64+r+(3^p-1)) (lastLow p r)).raise (by omega)
  | lo =>
    exact ((interval (64+r) (64+r+(3^p-1))).or (hi.eq_const h (lastLow p r))).raise
      (by omega)

theorem site_visit (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    (hi : Affine R p (fun x => (i x).val)) (v : Pin) (b : Bool) :
    Within (fun x => R x ∧ pin (site p r (i x)) = v) (9+4*t)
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
    (hi : Affine R p (fun x => (i x).val)) : Arg R (9+4*t) z i :=
  ⟨eqPin h hi,fun v => site_visit h hr hn hz hi v true,
    fun v => site_visit h hr hn hz hi v false⟩

theorem arg_const (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    (j : Fin (Route.n p r)) : Arg R (9+4*t) z (fun _ => j) :=
  arg_site h hr hn hz (Affine.const j.val)

theorem low_endpoint (r : Nat) (j : BeforeAfter.Site (3^p-1)) :
    pin (site p r (ShearGate.low (64+r) j)) = .lo ∧
    dist (site p r (ShearGate.low (64+r) j)) = j.val := by
  cases j using Fin.lastCases <;>
    simp only [ShearGate.low,Fin.lastCases_castSucc,Fin.lastCases_last,CarryLeaf.Quad.lo,
      CarryLeaf.Quad.top,Fin.val_castSucc,Fin.val_natAdd,Fin.val_castAdd,Fin.val_last,Carry.rest,
      site] <;> (repeat' split) <;> simp [pin,dist] <;> omega

theorem high_endpoint (r : Nat) (j : BeforeAfter.Site (3^p-1)) :
    pin (site p r (ShearGate.high (64+r) j)) = .hi ∧
    dist (site p r (ShearGate.high (64+r) j)) = j.val := by
  cases j using Fin.lastCases <;>
    simp only [ShearGate.high,Fin.lastCases_castSucc,Fin.lastCases_last,CarryLeaf.Quad.hi,
      CarryLeaf.Quad.mate,Fin.val_castSucc,Fin.val_natAdd,Fin.val_last,
      site] <;> (repeat' split) <;> simp [pin,dist] <;> omega

theorem arg_low (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    {j : Bits n → BeforeAfter.Site (3^p-1)} (hj : Affine R p (fun x => (j x).val)) :
    Arg R (9+4*t) z (fun x => ShearGate.low (64+r) (j x)) :=
  arg_known h hr hn hz .lo (fun x _ => (low_endpoint r (j x)).1)
    (hj.congr (fun x _ => (low_endpoint r (j x)).2.symm))

theorem arg_high (h : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) (hz : Raw z)
    {j : Bits n → BeforeAfter.Site (3^p-1)} (hj : Affine R p (fun x => (j x).val)) :
    Arg R (9+4*t) z (fun x => ShearGate.high (64+r) (j x)) :=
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
end ReturnFocus.D300Location