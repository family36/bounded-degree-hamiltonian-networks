import D300Within
import Locality
import Decoder

namespace ReturnFocus.D300Cert
open Formula (Bits)
open D300Formula (Reads)
open Locality (Op)
open scoped Classical
variable {n t k d q : Nat} {R S : Bits n → Prop} {f g : Bits n → Op}
variable {α : Type}

abbrev Piece (n : Nat) := Op × (Bits n → Prop)

noncomputable def out (x : Bits n) : List (Piece n) → List Op
  | [] => []
  | u::l => if u.2 x then u.1 :: out x l else out x l

noncomputable def want (R : Bits n → Prop) (f : Bits n → Op) (x : Bits n) :=
  if R x ∧ f x ≠ .nop ∧ f x ≠ .ring then [f x] else []

/-- k bits pay for all branches together. Only the final tests count
    toward formula depth. There is no condition on the intermediate
    semantic classifications used to split R. -/
def LocalCover (t k : Nat) (R : Bits n → Prop) (f : Bits n → Op) : Prop :=
  ∃ l : List (Piece n), l.length ≤ 2^k ∧
    (∀ u ∈ l, Reads (19+4*t) u.2) ∧ ∀ x, out x l = want R f x

theorem out_append (x : Bits n) (a b : List (Piece n)) :
    out x (a++b) = out x a ++ out x b := by
  induction a with
  | nil => rfl
  | cons u a ih =>
    rw [List.cons_append,out,out,ih]
    split <;> rfl

theorem LocalCover.raise (hf : LocalCover t k R f) (hle : k ≤ d) :
    LocalCover t d R f := by
  obtain ⟨l,hl,hr,he⟩ := hf
  exact ⟨l,Nat.le_trans hl (Nat.pow_le_pow_right (by decide) hle),hr,he⟩

theorem LocalCover.congr (hf : LocalCover t k R f) (he : ∀ x, R x → f x = g x) :
    LocalCover t k R g := by
  obtain ⟨l,hl,hr,hh⟩ := hf
  refine ⟨l,hl,hr,fun x => ?_⟩
  rw [hh]
  by_cases h : R x
  · simp [want,h,he x h]
  · simp [want,h]

theorem LocalCover.domain (hf : LocalCover t k R f) (he : ∀ x, R x ↔ S x) :
    LocalCover t k S f := (funext (fun x => propext (he x))) ▸ hf

theorem LocalCover.idle (he : ∀ x, R x → f x = .nop ∨ f x = .ring) :
    LocalCover t k R f := by
  refine ⟨[],Nat.zero_le _,by simp,fun x => ?_⟩
  by_cases hr : R x
  · rcases he x hr with h|h <;> simp [out,want,h]
  · simp [out,want,hr]

theorem LocalCover.restrict (hf : LocalCover t k (fun x => R x ∧ S x) f)
    (he : ∀ x, R x → ¬ S x → f x = .nop ∨ f x = .ring) : LocalCover t k R f := by
  obtain ⟨l,hl,hr,hh⟩ := hf
  refine ⟨l,hl,hr,fun x => ?_⟩
  rw [hh]
  by_cases h : R x
  · by_cases hs : S x
    · simp [want,hs]
    · rcases he x h hs with he'|he' <;> simp [want,he']
  · simp [want,h]

theorem LocalCover.fixed (v : Op) (hr : Reads (19+4*t) R) (he : ∀ x, R x → f x = v) :
    LocalCover t 0 R f := by
  by_cases hv : v = .nop ∨ v = .ring
  · apply LocalCover.idle
    intro x hx
    rw [he x hx]
    exact hv
  have hs := not_or.mp hv
  refine ⟨[(v,R)],by simp,by simpa using hr,fun x => ?_⟩
  by_cases hx : R x
  · simp [out,want,hx,he x hx,hs.1,hs.2]
  · simp [out,want,hx]

private theorem build (A : List α) (c : Bits n → α) (hn : A.Nodup)
    (sub : ∀ y ∈ A, LocalCover t k (fun x => R x ∧ c x = y) f) :
    ∃ l : List (Piece n), l.length ≤ A.length*2^k ∧
      (∀ u ∈ l, Reads (19+4*t) u.2) ∧
      ∀ x, out x l = want (fun z => R z ∧ c z ∈ A) f x := by
  induction A with
  | nil => exact ⟨[],by simp,by simp,fun x => by simp [out,want]⟩
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,ra,ea⟩ := sub y List.mem_cons_self
    obtain ⟨b,hb,rb,eb⟩ := ih hys (fun z hz => sub z (List.mem_cons_of_mem _ hz))
    refine ⟨a++b,?_,?_,fun x => ?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro u hu
      exact (List.mem_append.mp hu).elim (ra u) (rb u)
    · rw [out_append,ea,eb]
      by_cases h : c x = y
      · simp [want,h,hy]
      · simp [want,h]

theorem LocalCover.split (A : List α) (c : Bits n → α) (hn : A.Nodup)
    (hl : A.length ≤ 2^d) (hc : ∀ x, R x → f x ≠ .nop → f x ≠ .ring → c x ∈ A)
    (sub : ∀ y ∈ A, LocalCover t k (fun x => R x ∧ c x = y) f) :
    LocalCover t (d+k) R f := by
  obtain ⟨l,hl',hr,he⟩ := build A c hn sub
  refine ⟨l,by rw [Nat.pow_add]; exact Nat.le_trans hl' (Nat.mul_le_mul_right _ hl),
    hr,fun x => ?_⟩
  rw [he]
  unfold want
  have iff' : ((R x ∧ c x ∈ A) ∧ f x ≠ .nop ∧ f x ≠ .ring) ↔
      (R x ∧ f x ≠ .nop ∧ f x ≠ .ring) :=
    ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hc x h.1 h.2.1 h.2.2⟩,h.2⟩⟩
  simp only [iff']

theorem LocalCover.fin (c : Bits n → Fin q) (hl : q ≤ 2^d)
    (sub : ∀ y, LocalCover t k (fun x => R x ∧ c x = y) f) :
    LocalCover t (d+k) R f :=
  LocalCover.split (List.finRange q) c (List.nodup_finRange q)
    (by rw [List.length_finRange]; exact hl) (fun _ _ _ _ => List.mem_finRange _)
    (fun y _ => sub y)

theorem LocalCover.bool (c : Bits n → Bool)
    (sub : ∀ y, LocalCover t k (fun x => R x ∧ c x = y) f) :
    LocalCover t (1+k) R f :=
  LocalCover.split [false,true] c (by simp) (by decide)
    (fun x _ _ _ => by cases c x <;> simp) (fun y _ => sub y)

private theorem clean (l : List α) :
    ∃ a : List α, a.Nodup ∧ a.length ≤ l.length ∧ ∀ j, j ∈ a ↔ j ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons u l ih =>
    obtain ⟨a,ha,hl,he⟩ := ih
    by_cases hu : u ∈ a
    · refine ⟨a,ha,by simp; omega,fun j => ?_⟩
      rw [List.mem_cons,← he]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ hu) id⟩
    · exact ⟨u::a,List.nodup_cons.mpr ⟨hu,ha⟩,by simpa using hl,fun j => by simp [he]⟩

/-- Candidates may repeat. Only tests for nonempty ordinary addresses
    are needed. An unused candidate need not even be legal. -/
theorem LocalCover.terminal (l : List Op) (hl : l.length ≤ 2^k)
    (hc : ∀ x, R x → f x ≠ .nop → f x ≠ .ring → f x ∈ l)
    (ht : ∀ g ∈ l, g ≠ .nop → g ≠ .ring → Reads (19+4*t) (fun x => R x ∧ f x = g)) :
    LocalCover t k R f := by
  obtain ⟨a,ha,hs,he⟩ := clean l
  rw [← Nat.add_zero k]
  refine LocalCover.split a f ha (Nat.le_trans hs hl)
    (fun x hx hn hr => (he _).mpr (hc x hx hn hr)) ?_
  intro g hg
  by_cases hu : g = .nop ∨ g = .ring
  · exact LocalCover.idle (fun _ h => h.2.symm ▸ hu)
  exact LocalCover.fixed g (ht g ((he _).mp hg) (not_or.mp hu).1 (not_or.mp hu).2)
    (fun _ h => h.2)

theorem LocalCover.empty (he : ∀ x, R x → f x = .nop) : LocalCover t k R f :=
  LocalCover.idle (fun x hx => Or.inl (he x hx))

theorem LocalCover.guard (P : Bits n → Prop) {H : Nat} (_hr : Reads H P)
    (he : ∀ x, R x → ¬ P x → f x = .nop)
    (sub : LocalCover t k (fun x => R x ∧ P x) f) : LocalCover t k R f :=
  sub.restrict (fun x hx hn => Or.inl (he x hx hn))

theorem LocalCover.codec (C : Decoder.Codec α d) (c : Bits n → α)
    (sub : ∀ y, LocalCover t k (fun x => R x ∧ c x = y) f) : LocalCover t (d+k) R f := by
  let A := (List.finRange (2^d)).map (fun j => C.dec (ClockCycle.binary j))
  obtain ⟨a,ha,hl,he⟩ := clean A
  refine LocalCover.split a c ha (by simpa [A] using hl) ?_ (fun y _ => sub y)
  intro x _ _ _
  apply (he _).mpr
  exact List.mem_map.mpr ⟨ClockCycle.num (C.enc (c x)), List.mem_finRange _,
    by simp [ClockCycle.binary_num,C.left]⟩

#check LocalCover
#check LocalCover.split
#check LocalCover.fin
#check LocalCover.bool
#check LocalCover.terminal
#print axioms LocalCover.raise
#print axioms LocalCover.congr
#print axioms LocalCover.domain
#print axioms LocalCover.idle
#print axioms LocalCover.restrict
#print axioms LocalCover.fixed
#print axioms LocalCover.split
#print axioms LocalCover.fin
#print axioms LocalCover.bool
#print axioms LocalCover.terminal
#print axioms LocalCover.empty
#print axioms LocalCover.guard
#print axioms LocalCover.codec
end ReturnFocus.D300Cert

