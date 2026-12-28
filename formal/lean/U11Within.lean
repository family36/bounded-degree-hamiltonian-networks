import U11Core

namespace ReturnFocus.U11Cert
open Formula (Bits)
open U11Formula (Reads)
variable {n h k d q : Nat} {R S F G : Bits n → Prop}

/-- A length-certified test whose result is required only inside R. -/
def Within (R : Bits n → Prop) (h : Nat) (F : Bits n → Prop) : Prop :=
  ∃ A, Reads h A ∧ ∀ x, R x → (A x ↔ F x)

theorem Within.ofReads (hf : Reads h F) : Within R h F := ⟨F,hf,fun _ _ => Iff.rfl⟩

theorem Within.constant (a : Prop) : Within R h (fun _ => a) :=
  ofReads (Reads.constant _)

theorem Within.congr (hf : Within R h F) (he : ∀ x, R x → (F x ↔ G x)) :
    Within R h G := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨A,hA,fun x hr => (ha x hr).trans (he x hr)⟩

theorem Within.mono (hf : Within R h F) (hs : ∀ x, S x → R x) : Within S h F := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨A,hA,fun x hx => ha x (hs x hx)⟩

theorem Within.raise (hf : Within R h F) (hle : h ≤ k) : Within R k F := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨A,hA.raise hle,ha⟩

theorem Within.neg (hf : Within R h F) : Within R h (fun x => ¬ F x) := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨_,hA.neg,fun x hr => not_congr (ha x hr)⟩

theorem Within.and (hf : Within R h F) (hg : Within R h G) :
    Within R (h+1) (fun x => F x ∧ G x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨_,hA.and hB,fun x hr => and_congr (ha x hr) (hb x hr)⟩

theorem Within.or (hf : Within R h F) (hg : Within R h G) :
    Within R (h+1) (fun x => F x ∨ G x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨_,hA.or hB,fun x hr => or_congr (ha x hr) (hb x hr)⟩

theorem Within.andRight (hf : Within R h F) (hg : Within (fun x => R x ∧ F x) h G) :
    Within R (h+1) (fun x => F x ∧ G x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨_,hA.and hB,fun x hr => ?_⟩
  exact ⟨fun ⟨u,v⟩ => ⟨(ha x hr).mp u,(hb x ⟨hr,(ha x hr).mp u⟩).mp v⟩,
         fun ⟨u,v⟩ => ⟨(ha x hr).mpr u,(hb x ⟨hr,u⟩).mpr v⟩⟩

theorem Within.close (hf : Within R k F) (hr : Reads h R) :
    Reads (max h k+1) (fun x => R x ∧ F x) := by
  obtain ⟨A,hA,ha⟩ := hf
  apply ((hr.raise (Nat.le_max_left _ k)).and (hA.raise (Nat.le_max_right h _))).congr
  exact fun x => ⟨fun ⟨u,v⟩ => ⟨u,(ha x u).mp v⟩,fun ⟨u,v⟩ => ⟨u,(ha x u).mpr v⟩⟩

theorem Within.existsFin {A : Fin q → Bits n → Prop} (hb : q ≤ 2^d)
    (hf : ∀ y, Within R h (A y)) : Within R (h+d) (fun x => ∃ y, A y x) := by
  let B := fun y => Classical.choose (hf y)
  have hB (y) : Reads h (B y) ∧ ∀ x, R x → (B y x ↔ A y x) := Classical.choose_spec (hf y)
  exact ⟨_,Reads.existsFin (F:=B) hb (fun y => (hB y).1),
    fun x hx => exists_congr (fun y => (hB y).2 x hx)⟩

theorem Within.forallFin {A : Fin q → Bits n → Prop} (hb : q ≤ 2^d)
    (hf : ∀ y, Within R h (A y)) : Within R (h+d) (fun x => ∀ y, A y x) := by
  let B := fun y => Classical.choose (hf y)
  have hB (y) : Reads h (B y) ∧ ∀ x, R x → (B y x ↔ A y x) := Classical.choose_spec (hf y)
  exact ⟨_,Reads.forallFin (F:=B) hb (fun y => (hB y).1),
    fun x hx => forall_congr' (fun y => (hB y).2 x hx)⟩

#check Reads.and
#print axioms Reads.and
#check Reads.or
#print axioms Reads.or
#check Reads.existsFin
#print axioms Reads.existsFin
#check Reads.forallFin
#print axioms Reads.forallFin
#check Within
#print axioms Within
#check Within.ofReads
#print axioms Within.ofReads
#check Within.constant
#print axioms Within.constant
#check Within.congr
#print axioms Within.congr
#check Within.mono
#print axioms Within.mono
#check Within.raise
#print axioms Within.raise
#check Within.neg
#print axioms Within.neg
#check Within.and
#print axioms Within.and
#check Within.or
#print axioms Within.or
#check Within.andRight
#print axioms Within.andRight
#check Within.close
#print axioms Within.close
#check Within.existsFin
#print axioms Within.existsFin
#check Within.forallFin
#print axioms Within.forallFin
end ReturnFocus.U11Cert
