import U11PinShear
import U11PinPatch
import U11PinLower
import U11Location
import U11Fetch

/- The frame and slot are fixed. At most four binary choices identify
   the truth table, the two extra wires and the borrowed wire. Each
   selected gate therefore uses at most 2^8 physical names on each part. -/
namespace ReturnFocus.U11Pin
open Formula (Bits)
open D300 (Root scanWidth)
open U11Formula (Raw)
open U11Location (Affine arg_site arg_low arg_high spare_width)
variable {n p r t a T : Nat} {R : Bits n → Prop} {z d : Bits n → Nat}

theorem lines (root : Root p a t T) (hr : r < 10*3^p)
    (hn : n ≤ 2^T) (hz : Raw z) : Lines p r t z :=
  ⟨fun hi => arg_site root hr hn hz hi,
   fun hi => arg_low root hr hn hz hi,
   fun hi => arg_high root hr hn hz hi⟩

theorem pred_bound (hb : ∀ x, R x → d x < 26*3^p) :
    ∀ x, R x → d x < 2^(scanWidth p-2) := by
  intro x hx
  have := spare_width p
  have := hb x hx
  omega

theorem gates (root : Root p a t T) (hr : r < 10*3^p) (hn : n ≤ 2^T) :
    Gates p r t 12 n root.size hr := by
  have hd : n ≤ 2^(9+U11Formula.g t) := Nat.le_trans hn (Nat.pow_le_pow_right
    (by decide) (by have := U11Digits.two_long root; omega))
  constructor
  · intro S y j v i g l hS hz hj hb ht hs hl
    exact shear root root.size hr (lines root hr hn hz)
      (U11Fetch.fetch (R:=S) hd hz) v i g l hS hj (pred_bound hb) ht hs hl
  · intro S y j v i u hS hz hj hb hu
    exact (patch root (lines root hr hn hz) (U11Fetch.fetch (R:=S) hd hz)
      v i u hS (Affine.raw hj (pred_bound hb)) hu).raise (by decide)
  · intro S y j v i u hS hz hj hb hu
    exact lower root (lines root hr hn hz) (U11Fetch.fetch (R:=S) hd hz)
      v i u hS (Affine.raw hj (pred_bound hb)) hu
  · intro S y i hS hz
    exact (neg (lines root hr hn hz) (U11Fetch.fetch (R:=S) hd hz) i hS).raise (by decide)

theorem of_root (root : Root p a t T) (hr : r < 10*3^p) :
    Gates p r t 12 (Hierarchy.s a) root.size hr :=
  gates root hr root.long.1

theorem gates23 (root : Root p a t T) (hr : r < 10*3^p) :
    Gates p r t 23 (Hierarchy.s a) root.size hr :=
  (of_root root hr).raise (by decide)

#check gates
#check of_root
#check gates23
#print axioms lines
#print axioms pred_bound
#print axioms gates
#print axioms of_root
#print axioms gates23
end ReturnFocus.U11Pin
