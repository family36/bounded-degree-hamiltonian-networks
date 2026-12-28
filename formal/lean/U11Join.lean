import U11Sector
import DWordBranches

namespace ReturnFocus.U11Join
open Locality (Op)
open Formula (Bits)
open U11Formula (Reads)
open U11Cert (LocalCover)
open D300Cert (Piece out out_append want)
open D300Word (reader depth blockSize)
open ClockCycle (value)
open Hierarchy (s)
open scoped Classical

/-- Concatenate one witness per quotient. Each summand pays for its own list.
    Distinct quotients ensure that no address can fire in two lists. -/
private theorem collect {n t : Nat} (f : Bits n → Op) (sec : Bits n → Nat)
    (k : Nat → Nat) (A : List Nat) (hd : A.Nodup)
    (sub : ∀ q ∈ A, LocalCover t (k q) (fun x => sec x = q) f) :
    ∃ l : List (Piece n), l.length ≤ (A.map (fun q => 2^k q)).sum ∧
      (∀ u ∈ l, Reads (19+U11Formula.g t) u.2) ∧ ∀ x, out x l = want (fun z => sec z ∈ A) f x := by
  induction A with
  | nil => exact ⟨[],by simp,by simp,fun x => by simp [out,want]⟩
  | cons q qs ih =>
    obtain ⟨hq,hqs⟩ := List.nodup_cons.mp hd
    obtain ⟨a,ha,ra,ea⟩ := sub q List.mem_cons_self
    obtain ⟨b,hb,rb,eb⟩ := ih hqs (fun j hj => sub j (List.mem_cons_of_mem _ hj))
    refine ⟨a ++ b,?_,?_,fun x => ?_⟩
    · rw [List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add ha hb
    · intro u hu
      exact (List.mem_append.mp hu).elim (ra u) (rb u)
    · rw [out_append,ea,eb]
      by_cases e : sec x = q
      · simp [want,e,hq]
      · simp [want,e]

/-- The very same list satisfies the six-term budget, the individual test
    bounds and the exact output equation, including ring and idle addresses. -/
theorem pieces {p r a t T : Nat} (root : D300.Root p a t T) (hr : r < 10*3^p) :
    ∃ l : List (Piece (s a)), l.length ≤ DWordCap.B ∧
      (∀ u ∈ l, Reads (19+U11Formula.g t) u.2) ∧
      ∀ x, out x l = want (fun _ => True) (fun z : Bits (s a) =>
        reader root.size hr (value (s a) z)) x := by
  let sec (x : Bits (s a)) := value (s a) x / blockSize p
  let f (x : Bits (s a)) := reader root.size hr (value (s a) x)
  let k : Nat → Nat
    | 3 | 4 => 22+12
    | 5 => 12+12
    | _ => 6+22+12
  have sub : ∀ q ∈ [1,2,3,4,5,6], LocalCover t (k q) (fun x => sec x = q) f := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact U11Sector.fan root hr
    · exact U11Sector.cut root hr
    · exact U11Sector.patch root hr
    · exact U11Sector.lower root hr
    · exact U11Sector.neg root hr
    · exact U11Sector.back root hr
  have cost : ([1,2,3,4,5,6].map (fun q => 2^k q)).sum = DWordCap.B := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      ← Nat.add_assoc]
    exact DWordCap.sectors
  obtain ⟨l,hl,hrd,he⟩ := collect f sec k [1,2,3,4,5,6] (by decide) sub
  rw [cost] at hl
  refine ⟨l,hl,hrd,fun x => ?_⟩
  change out x l = want (fun _ => True) f x
  rw [he]
  by_cases hn : f x = .nop
  · simp [want,hn]
  by_cases hg : f x = .ring
  · simp [want,hg]
  have hx : sec x ∈ [1,2,3,4,5,6] := U11Part.ordinary_region root.size hr
    (depth p r) (value (s a) x % blockSize p) (sec x) hn hg
  simp [want,hx]

#check U11Cert.LocalCover
#check out_append
#check U11Part.ordinary_region
#check DWordCap.B
#check DWordCap.sectors
#check U11Sector.fan
#check U11Sector.cut
#check U11Sector.patch
#check U11Sector.lower
#check U11Sector.neg
#check U11Sector.back
#check collect
#check pieces
#print axioms U11Cert.LocalCover
#print axioms out_append
#print axioms U11Part.ordinary_region
#print axioms DWordCap.B
#print axioms DWordCap.sectors
#print axioms U11Sector.fan
#print axioms U11Sector.cut
#print axioms U11Sector.patch
#print axioms U11Sector.lower
#print axioms U11Sector.neg
#print axioms U11Sector.back
#print axioms collect
#print axioms pieces
end ReturnFocus.U11Join
