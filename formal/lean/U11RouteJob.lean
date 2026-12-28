import ShearRoute
import U11CutJob

/-!
A pair of prefix operations uses both halves of a shear budget.
The whole program is translated after concatenation. Its size bound
and its simulation on all inputs refer to the same list of gates.
-/
namespace ReturnFocus.U11Route
open BeforeAfter
open CarryLeaf (Realizes)
open Locality
open SeedLower (hardware Hooks)
variable {n k p r : Nat}

/-- The inverse is executed on the output of the first operation. -/
theorem pair_step (a : Carry.Assign k n) (i : U11Cut.Job n) (d : Carry.Data k n) :
    ShearGate.step a i.hi (ShearGate.rev i.g) (ShearGate.step a i.lo i.g d) =
      write d (i.act (load a d)) := by
  rw [ShearGate.step, ShearGate.step, load_write _ _ _ (ShearGate.positive_same _ _ _)]
  rfl

theorem compile_pair (a : Carry.Assign k n) (hn : 7 ≤ Carry.size k n) (i : U11Cut.Job n) :
    Realizes Carry.pack (fun d => write d (i.act (load a d))) (ShearGate.cost k n) := by
  obtain ⟨w,hw,hv,he⟩ := ShearGate.compose
    (ShearGate.compile_positive a i.lo i.g hn)
    (ShearGate.compile_positive a i.hi (ShearGate.rev i.g) hn)
  exact ⟨w,hw,hv,fun d => (he d).trans (congrArg Carry.pack (pair_step a i d))⟩

/-- No prefix is assumed to pass, and no auxiliary wire is initialized. -/
theorem compile_jobs (a : Carry.Assign k n) (hn : 7 ≤ Carry.size k n)
    (l : List (U11Cut.Job n)) :
    Realizes Carry.pack (fun d => write d (U11Cut.play l (load a d)))
      (l.length * ShearGate.cost k n) := by
  induction l with
  | nil =>
    refine ⟨[],Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h),fun d => ?_⟩
    dsimp only
    rw [U11Cut.play,write_load]
    rfl
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    obtain ⟨w,hw,hv,he⟩ := ShearGate.compose (compile_pair a hn i) ih
    refine ⟨w,hw,hv,fun d => (he d).trans ?_⟩
    dsimp only
    rw [load_write _ _ _ (i.same _),U11Cut.play]
    rfl

/-- Put the old guarded prefix (the fan in the application) first. -/
theorem compile_both (a : Carry.Assign k n) (hn : 7 ≤ Carry.size k n)
    (c : Code n) (l : List (U11Cut.Job n)) :
    Realizes Carry.pack (fun d => write d (U11Cut.play l (play c (load a d))))
      ((c.length + l.length) * ShearGate.cost k n) := by
  have first : Realizes Carry.pack (fun d => write d (play c (load a d)))
      (c.length * ShearGate.cost k n) := by
    obtain ⟨w,hw,hv,he⟩ := ShearGate.compile_code a hn c
    exact ⟨w,hw,hv,fun d => (he (Carry.pack d)).trans (physical_eval a c d)⟩
  rw [Nat.add_mul]
  obtain ⟨w,hw,hv,he⟩ := ShearGate.compose first (compile_jobs a hn l)
  refine ⟨w,hw,hv,fun d => (he d).trans ?_⟩
  dsimp only
  rw [load_write _ _ _ (play_same _ _)]
  rfl

/-- Translate once for every color, paying the routing factor once per gate. -/
theorem routed (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    {m : Nat} {f : Carry.Data (64+r) (3^p-1) → Carry.Data (64+r) (3^p-1)}
    (h : Realizes Carry.pack f (m * ShearGate.cost (64+r) (3^p-1))) :
    ∃ u : List Op, u.length ≤ m * (2^33 * 27^p) ∧
      (∀ g ∈ u, Invariant.Ordinary g) ∧
      ∀ β d, Assembler.run (hardware p r) β u (Route.π p r (Carry.pack d)) =
        Route.π p r (Carry.pack (f d)) := by
  obtain ⟨w,hw,hv,he⟩ := h
  refine ⟨w.flatMap (Route.lower p r),?_,Route.word_ordinary p r w,?_⟩
  · refine Nat.le_trans (Route.word_size p r w)
      (Nat.le_trans (Nat.mul_le_mul_right _ hw) ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left m (ShearRoute.raw_bound hr hc)
  · intro β d
    exact (Route.word_translation p r (Hooks p) β w hv (Carry.pack d)).trans
      (congrArg (Route.π p r) (he d))

/-- In particular a single pair fits the individual routed bound. -/
theorem routed_pair (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (i : U11Cut.Job (3^p-1)) :
    ∃ u : List Op, u.length ≤ 2^33 * 27^p ∧ (∀ g ∈ u, Invariant.Ordinary g) ∧
      ∀ β d, Assembler.run (hardware p r) β u (Route.π p r (Carry.pack d)) =
        Route.π p r (Carry.pack (write d (i.act (load (Carry.baseAssign p r hr hc) d)))) := by
  have hn : 7 ≤ Carry.size (64+r) (3^p-1) := by unfold Carry.size Carry.rest; omega
  have h := compile_pair (Carry.baseAssign p r hr hc) hn i
  rw [← Nat.one_mul (ShearGate.cost _ _)] at h
  simpa only [Nat.one_mul] using routed hr hc h

/-- Assemble the after macro from the two mathematical properties of the cut list. -/
theorem after_of (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (l : List (U11Cut.Job (3^p-1))) (hl : l.length = (3^p-1)+(3^p-1))
    (ha : ∀ x, canon (U11Cut.play l (play (guarded .opened (fan (3^p-1) false)) x)) =
      Ring.after (canon x)) :
    ∃ u : List Op, u.length ≤ ((3^p-1)+(3^p-1)+(3^p-1)) * (2^33 * 27^p) ∧
      (∀ g ∈ u, Invariant.Ordinary g) ∧
      ∀ β x, Assembler.run (hardware p r) β u (Route.π p r x) =
        Route.π p r (Assembler.Macro.eval (Carry.baseAssign p r hr hc) .after x) := by
  have hn : 7 ≤ Carry.size (64+r) (3^p-1) := by unfold Carry.size Carry.rest; omega
  obtain ⟨u,hu,hv,he⟩ := routed hr hc (compile_both (Carry.baseAssign p r hr hc)
    hn (guarded .opened (fan (3^p-1) false)) l)
  refine ⟨u,?_,hv,fun β x => ?_⟩
  · rw [BeforeAfter.guarded,List.length_map,fan_length,hl,← Nat.add_assoc] at hu
    exact hu
  · have h := he β (Carry.unpack (k:=64+r) (m:=3^p-1) x)
    rw [Carry.pack_unpack,write,ha,canon_load] at h
    exact h

#check ShearGate.compile_positive
#print axioms ShearGate.compile_positive
#check ShearGate.compose
#print axioms ShearGate.compose
#check load_write
#print axioms load_write
#check U11Cut.Job.same
#print axioms U11Cut.Job.same
#check ShearGate.compile_code
#print axioms ShearGate.compile_code
#check physical_eval
#print axioms physical_eval
#check Route.word_size
#print axioms Route.word_size
#check Route.word_translation
#print axioms Route.word_translation
#check Route.word_ordinary
#print axioms Route.word_ordinary
#check ShearRoute.raw_bound
#print axioms ShearRoute.raw_bound
#check pair_step
#print axioms pair_step
#check compile_pair
#print axioms compile_pair
#check compile_jobs
#print axioms compile_jobs
#check compile_both
#print axioms compile_both
#check routed
#print axioms routed
#check routed_pair
#print axioms routed_pair
#check after_of
#print axioms after_of
end ReturnFocus.U11Route
