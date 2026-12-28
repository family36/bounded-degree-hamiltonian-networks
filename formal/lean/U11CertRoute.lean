import D300Perm
import U11Cert
import U11Short
import U11PartitionShape

/-!
Split the real selector into a six-point permutation and a gate index.
The selector predicate remains a short raw field, and does not pay
for a branch. The two tests run side by side before meeting the domain.
-/
namespace ReturnFocus.U11Cert
open Formula (Bits)
open U11Formula (Reads Raw)
open U11Digits (Short)
open D300 (Root scanWidth)
open U11Part (perm pred)
open Hierarchy (s)
open GuardScan (Perm)
open Locality (Op)

variable {p a t T h k d : Nat} {R : Bits (s a) → Prop} {f : Bits (s a) → Op}
  {u i : Bits (s a) → Nat}

theorem pred_short (R : Bits (s a) → Prop) (hu : Raw u) (hh : h ≤ scanWidth p) :
    Short R p (fun x => pred h (u x)) :=
  ⟨hu.predicate h,fun x _ => Nat.lt_of_lt_of_le (GuardScan.pred_fits h u x)
    (Nat.pow_le_pow_right (by decide) hh)⟩

theorem LocalCover.routeBy (C : Decoder.Codec Perm d) (root : Root p a t T)
    (hR : Reads (10+U11Formula.g t) R) (hu : Raw u) (hh : h ≤ scanWidth p)
    (hi : Raw i) (hi' : ∀ x, i x < 2^12)
    (sub : ∀ q : Perm, ∀ j : Fin (2^12), ∀ S : Bits (s a) → Prop,
      Reads (11+U11Formula.g t) S → (∀ x, S x → R x) →
      (∀ x, S x → perm h (u x) = q) → (∀ x, S x → i x = j.val) →
      Short S p (fun x => pred h (u x)) → LocalCover t k S f) :
    LocalCover t (d+12+k) R f := by
  rw [Nat.add_assoc]
  refine LocalCover.codec C (fun x => perm h (u x)) ?_
  intro q
  refine LocalCover.fin (fun x => ⟨i x,hi' x⟩) (Nat.le_refl _) ?_
  intro j
  refine sub q j _ ?_ (fun _ hx => hx.1.1) (fun _ hx => hx.1.2)
    (fun _ hx => congrArg Fin.val hx.2) (pred_short _ hu hh)
  have hp := Reads.route hu (Nat.le_trans hh root.short.1) q
  have ht := U11Digits.two_long root
  have he := hi.eq_const root.long.1 j.val
  have hm := (hp.raise (show U11Formula.g t+3 ≤ 9+U11Formula.g t by omega)).and (he.raise (by omega))
  apply ((hR.and (hm.raise (by omega))).raise (show 10+U11Formula.g t+1 ≤ 11+U11Formula.g t by omega)).congr
  intro x
  exact ⟨fun e => ⟨⟨e.1,e.2.1⟩,Fin.ext e.2.2⟩,
    fun e => ⟨e.1.1,e.1.2,congrArg Fin.val e.2⟩⟩

theorem LocalCover.route (root : Root p a t T)
    (hR : Reads (10+U11Formula.g t) R) (hu : Raw u) (hh : h ≤ scanWidth p)
    (hi : Raw i) (hi' : ∀ x, i x < 2^12)
    (sub : ∀ q : Perm, ∀ j : Fin (2^12), ∀ S : Bits (s a) → Prop,
      Reads (11+U11Formula.g t) S → (∀ x, S x → R x) →
      (∀ x, S x → perm h (u x) = q) → (∀ x, S x → i x = j.val) →
      Short S p (fun x => pred h (u x)) → LocalCover t k S f) :
    LocalCover t (10+12+k) R f :=
  LocalCover.routeBy D300Cert.perm10 root hR hu hh hi hi' sub

theorem LocalCover.instruction (root : Root p a t T) (hR : Reads (10+U11Formula.g t) R)
    (hi : Raw i) (hi' : ∀ x, i x < 2^12)
    (sub : ∀ j : Fin (2^12), ∀ S : Bits (s a) → Prop, Reads (11+U11Formula.g t) S →
      (∀ x, S x → R x) → (∀ x, S x → i x = j.val) → LocalCover t k S f) :
    LocalCover t (12+k) R f := by
  refine LocalCover.fin (fun x => ⟨i x,hi' x⟩) (Nat.le_refl _) ?_
  intro j
  refine sub j _ ?_ (fun _ hx => hx.1) (fun _ hx => congrArg Fin.val hx.2)
  have ht := U11Digits.two_long root
  have he := hi.eq_const root.long.1 j.val
  apply ((hR.and (he.raise (by omega))).raise (show 10+U11Formula.g t+1 ≤ 11+U11Formula.g t by omega)).congr
  intro x
  exact ⟨fun e => ⟨e.1,Fin.ext e.2⟩,fun e => ⟨e.1,congrArg Fin.val e.2⟩⟩

#check pred_short
#check LocalCover.routeBy
#check LocalCover.route
#check LocalCover.instruction
#print axioms pred_short
#print axioms LocalCover.routeBy
#print axioms LocalCover.route
#print axioms LocalCover.instruction
end ReturnFocus.U11Cert
