import U11LocationAffine
import ShearSelect
import D300ShearTests

/-!
Arithmetic predicates used by ShearScan.selected. The auxiliary edge
uses the two streams j and j/2 below 64, and j/16 and j/32 above.
No guess of a low correction bit is needed.
-/
namespace ReturnFocus.U11Digits
open Formula (Bits)
open D300 (Root scanWidth)
open U11Formula (Raw signed)
open U11Location (Affine)
open U11Cert (Within)
variable {n p a t T : Nat} {R : Bits n → Prop} {d l dst src : Bits n → Nat}

export D300Digits (edge_split)

theorem edge_first (hd : Raw d) (hb : ∀ x, R x → d x < 2^(scanWidth p-2)) :
    Affine (fun x => R x ∧ d x < 64) p (fun x => Carry.edge (d x)) := by
  refine ⟨d,fun x => d x / 2,hd,hd.div 1,?_,false,false,1,?_⟩
  · intro x h
    exact ⟨hb x h.1,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hb x h.1)⟩
  · intro x h
    simp [edge_split,h.2,signed]

theorem edge_second (hd : Raw d) (hb : ∀ x, R x → d x < 2^(scanWidth p-2)) :
    Affine (fun x => R x ∧ ¬ d x < 64) p (fun x => Carry.edge (d x)) := by
  refine ⟨fun x => d x/16,fun x => d x/32,hd.div 4,hd.div 5,?_,false,false,91,?_⟩
  · intro x h
    exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hb x h.1),
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hb x h.1)⟩
  · intro x h
    simp [edge_split,h.2,signed]

theorem edge_test (root : Root p a t T)
    (he : Affine R p (fun x => Carry.edge (d x)))
    (hl : Affine R p l) (ht : Affine R p dst) :
    Within R (8+U11Formula.g t) (fun x => ShearScan.auxOK (d x) (l x) (dst x) = true) := by
  have hlt := (he.lt hl root).raise (show 6+U11Formula.g t ≤ 7+U11Formula.g t by omega)
  apply ((hlt.or (he.eq ht root)).raise (show 7+U11Formula.g t+1 ≤ 8+U11Formula.g t by omega)).congr
  intro x _
  simp [ShearScan.auxOK]

theorem shear_aux (root : Root p a t T)
    (hd : Raw d) (hb : ∀ x, R x → d x < 2^(scanWidth p-2))
    (hl : Affine R p l) (ht : Affine R p dst) :
    Within R (10+U11Formula.g t) (fun x => ShearScan.auxOK (d x) (l x) (dst x) = true) := by
  have h := ((Affine.raw hd hb).lt_const root 64).raise (show 6+U11Formula.g t ≤ 8+U11Formula.g t by omega)
  have h₁ := h.andRight (edge_test root (edge_first hd hb)
    (hl.mono (fun _ h => h.1)) (ht.mono (fun _ h => h.1)))
  have h₂ := h.neg.andRight (edge_test root (edge_second hd hb)
    (hl.mono (fun _ h => h.1)) (ht.mono (fun _ h => h.1)))
  apply ((h₁.or h₂).raise (show 8+U11Formula.g t+1+1 ≤ 10+U11Formula.g t by omega)).congr
  intro x _
  by_cases hx : d x < 64 <;> simp [hx]

theorem shear_cell (root : Root p a t T) (k m : Nat)
    (hd : Raw d) (hb : ∀ x, R x → d x < 2^(scanWidth p-2))
    (hl : Affine R p l) (ht : Affine R p dst) (hs : Affine R p src)
    (hk : ∀ x, R x → k ≤ d x) :
    Within R (10+U11Formula.g t) (fun x =>
      ShearScan.bitOK k m (d x) (l x) (dst x) (src x) = true) := by
  have hd' := Affine.raw hd hb
  have hi := hd'.sub_const k hk
  have bound := hd'.lt_const root (k+(m+1))
  have live := (Affine.const 0).lt hl root
  have last := (hl.lt hi root).neg
  have left := ((bound.and live).raise (show 6+U11Formula.g t+1 ≤ 7+U11Formula.g t by omega)).and
    (last.raise (show 6+U11Formula.g t ≤ 7+U11Formula.g t by omega))
  have right := (hi.eq ht root).neg.and (hi.eq hs root).neg
  apply ((left.and right).raise (show 7+U11Formula.g t+1+1 ≤ 10+U11Formula.g t by omega)).congr
  intro x _
  simp only [ShearScan.bitOK,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not]
  exact ⟨fun ⟨⟨⟨b,c⟩,e⟩,f,g⟩ => ⟨⟨⟨⟨b,f⟩,g⟩,c⟩,e⟩,
         fun ⟨⟨⟨⟨b,f⟩,g⟩,c⟩,e⟩ => ⟨⟨⟨b,c⟩,e⟩,f,g⟩⟩

/-- A total site index. Outside the active branch its value is immaterial. -/
theorem shear_index (k m : Nat)
    (hd : Raw d) (hb : ∀ x, R x → d x < 2^(scanWidth p-2))
    (hk : ∀ x, R x → k ≤ d x)
    (hactive : ∀ x, R x → ShearScan.bitOK k m (d x) (l x) (dst x) (src x) = true) :
    ∃ i : Bits n → BeforeAfter.Site m,
      Affine R p (fun x => (i x).val) ∧ ∀ x, R x → (i x).val = d x-k := by
  let i (x : Bits n) : BeforeAfter.Site m :=
    if hi : d x-k < m+1 then ⟨_,hi⟩ else Fin.last m
  have hi (x) (hx : R x) : (i x).val = d x-k := by
    have h := hactive x hx
    simp only [ShearScan.bitOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := h.1.1.1.1
    simp [i,show d x-k < m+1 by omega]
  exact ⟨i,((Affine.raw hd hb).sub_const k hk).congr (fun x hx => (hi x hx).symm),hi⟩

#check edge_split
#print axioms edge_split
#check edge_first
#print axioms edge_first
#check edge_second
#print axioms edge_second
#check edge_test
#print axioms edge_test
#check shear_aux
#print axioms shear_aux
#check shear_cell
#print axioms shear_cell
#check shear_index
#print axioms shear_index
end ReturnFocus.U11Digits
