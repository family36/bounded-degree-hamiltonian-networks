import D300Cert
import D300Interface
import D300Word

namespace ReturnFocus.D300Cert
open ClockCycle
open Formula (Bits)
open D300Formula (Reads D)
open Hierarchy (s)
open Locality (Op)
open Invariant (Ordinary)
open scoped Classical
variable {a b p r t : Nat}

noncomputable def toBranch (u : Piece (s a)) : D300.Branch a :=
  ⟨u.1,fun i => decide (u.2 (binary i))⟩

noncomputable def branches (l : List (Piece (s a))) :=
  (l.filter (fun u => decide (Ordinary u.1))).map toBranch

theorem hits_eq (l : List (Piece (s a))) (i : Fin (2^(s a))) :
    D300.hits i (branches l) = (out (binary i) l).filter (fun g => decide (Ordinary g)) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases h : Ordinary u.1 <;> by_cases e : u.2 (binary i) <;>
      simp [branches,D300.hits,toBranch,h,e,out] at ih ⊢ <;> exact ih

/-- The local cover is allowed to include empty or illegal candidates
    with identically false guards. Discard all nonordinary candidates.
    The all-address equation and legality ensure no required hit is lost. -/
theorem LocalCover.formula {P : Bridge.Word Op (s a) b} {f : Bits (s a) → Op}
    (hf : LocalCover t 54 (fun _ => True) f)
    (hl : ∀ i, OpCodes.legal (P.name i)) (he : ∀ i, f (binary i) = P.name i) :
    D300.FormulaCover D t P := by
  obtain ⟨l,hk,hr,hv⟩ := hf
  refine ⟨branches l,?_,?_,?_⟩
  · rw [branches,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ l) hk
  · intro i
    rw [hits_eq,hv,want,he]
    by_cases hn : P.name i = .nop
    · right
      simp [hn]
    left
    by_cases hg : P.name i = .ring
    · simp [hg]
    have ho : Ordinary (P.name i) := ⟨hg,hl i⟩
    simp [hn,hg,ho]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hm,ho⟩ := List.mem_filter.mp hv
    obtain ⟨e,hd,hval⟩ := hr v hm
    refine ⟨of_decide_eq_true ho,e,hd,?_⟩
    intro i
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (hval _).symm

theorem reader_cover (hp : 20 ≤ p) (hr : r < 10*3^p)
    (hc : LocalCover t 54 (fun _ => True) (fun x : Bits (s a) =>
      D300Word.reader hp hr (value (s a) x))) :
    D300.FormulaCover D t (D300Word.seed hp hr (s a)) := by
  apply hc.formula (fun i => (D300Word.legal hp hr i).1)
  intro i
  rw [D300Word.name_eq]
  exact congrArg (D300Word.reader hp hr) (congrArg Fin.val (num_binary i))

theorem seed_of_cover (hp : 20 ≤ p) (hr : r < 10*3^p) (hs : 32*p ≤ s a)
    (hc : D300.FormulaCover D t (D300Word.seed hp hr (s a))) :
    D300.FormulaSeed D p r a t := by
  obtain ⟨l,he,ho⟩ := D300Word.onlyRing hp hr (D300Word.bounds p r).1 (D300Word.bounds p r).2
  have eq : D300.initial p r a l = D300Word.seed hp hr (s a) := by
    rw [D300Word.seed,he]
    rfl
  refine ⟨l,ho,?_,by rw [eq]; exact hc⟩
  rw [eq]
  exact ⟨D300Word.encode hp hr,D300Word.decode hp hr,
    fun x => (D300Word.inverse hp hr x).1,fun x => (D300Word.inverse hp hr x).2,
    D300Word.product hp hr hs⟩

def ReaderLaw : Prop :=
  ∀ p r a t T, ∀ h : D300.Root p a t T, ∀ hr : r < 10*3^p,
    LocalCover t 54 (fun _ => True) (fun x : Bits (s a) =>
      D300Word.reader h.size hr (value (s a) x))

theorem formula_law (hc : ReaderLaw) : D300.FormulaLaw D :=
  fun p r a t T h hr _ => seed_of_cover h.size hr h.lower
    (reader_cover h.size hr (hc p r a t T h hr))

#check LocalCover.formula
#check reader_cover
#check seed_of_cover
#check formula_law
#print axioms hits_eq
#print axioms LocalCover.formula
#print axioms reader_cover
#print axioms seed_of_cover
#print axioms formula_law
end ReturnFocus.D300Cert

