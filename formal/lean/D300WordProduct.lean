import D300WordSections

namespace ReturnFocus.D300Word
open ClockCycle Bridge
open Locality (Op)
open Invariant (Ordinary)
open SeedLower (hardware)
open ShearIndex (jobWidth)
open PaddedLeaf (pad)
variable {p r s h : Nat}

/-- A cut-row alignment costs at most J*U. This argument does not use
    the published p ≥ 165 estimate for the old layout. -/
theorem aligned_ok (hp : 20 ≤ p) (hr : r < 10*3^p)
    (hh : Route.n p r ≤ 2^h) (hu : 2^h ≤ 2*Route.n p r) :
    SeedLower.Shears 10 hr (capacity hp) (aligned hp hr h) := by
  intro j
  let extra := (J p-L p)*jobWidth p h
  obtain ⟨d,hd,he⟩ := Pitch.pad_form extra (jobs hp hr h) j
  change aligned hp hr h j = _ at he
  rw [he]
  refine ⟨?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate,jobs,ShearIndex.job_length _ _ hr]
    have count : J p - L p + 1 ≤ J p := by
      have e₁ := positive hp
      have e₂ : L p ≤ J p := Nat.le_trans (Nat.sub_le _ _) (SeedLower.ternary_bound p)
      omega
    calc
      jobWidth p h + d ≤ jobWidth p h + extra := Nat.add_le_add_left hd _
      _ = (J p - L p + 1) * jobWidth p h := by
        rw [Nat.succ_mul,Nat.add_comm]
      _ ≤ J p * 2^(8*p) := Nat.mul_le_mul count (widths hp hr hu).2.1
      _ = 2^(10*p) := by rw [J,← Nat.pow_add,show 2*p+8*p=10*p by omega]
  · intro g hg
    exact (List.mem_append.mp hg).elim
      (ShearIndex.job_ord _ _ _ _) (PaddedLeaf.idle_ord _ _)
  · intro β x
    rw [Assembler.run_append,PaddedLeaf.idle_run]
    exact ShearIndex.job_ok _ hh j _ _

theorem onlyRing (hp : 20 ≤ p) (hr : r < 10*3^p)
    (hh : Route.n p r ≤ 2^h) (hu : 2^h ≤ 2*Route.n p r) :
    ∃ t : List Op, timed hp hr h = .ring :: t ∧ ∀ g ∈ t, Ordinary g := by
  obtain ⟨t,ht,ho⟩ := SeedLower.tail_plain (aligned_ok hp hr hh hu) (terms hp hr)
    (Pitch.leaves p r h)
  rw [← compact] at ht
  let rest := (parts hp hr h).tail
  change Op.ring :: rest.flatten = Op.ring :: t at ht
  have ht' := (List.cons.inj ht).2
  refine ⟨List.replicate (blockSize p - 1) Op.nop ++ rest.flatMap (pad (blockSize p)),rfl,?_⟩
  intro g hg
  rcases List.mem_append.mp hg with e|e
  · exact PaddedLeaf.idle_ord _ _ e
  · refine PaddedLeaf.flat_ord _ _ (fun l hl => PaddedLeaf.pad_ord _ l ?_) g e
    intro a ha
    apply ho a
    rw [← ht']
    exact List.mem_flatten.mpr ⟨l,hl,ha⟩

/-- A concrete seed word with no choice of height or assignment left. -/
noncomputable def seed (hp : 20 ≤ p) (hr : r < 10*3^p) (s : Nat) :
    Word Op s (Route.n p r) :=
  Assembler.make s (hardware p r) .nop (timed hp hr (depth p r))

theorem legal (hp : 20 ≤ p) (hr : r < 10*3^p) (i : Fin (2^s)) :
    OpCodes.legal ((seed hp hr s).name i) ∧ ((seed hp hr s).name i = .ring ↔ i.val = 0) := by
  obtain ⟨t,ht,ho⟩ := onlyRing hp hr (bounds p r).1 (bounds p r).2
  rw [seed,ht]
  exact Invariant.zero_only t ho i

def encode (hp : 20 ≤ p) (hr : r < 10*3^p) :=
  Route.π p r ∘ Carry.enc (assign hp hr)
def decode (hp : 20 ≤ p) (hr : r < 10*3^p) :=
  Carry.dec (assign hp hr) ∘ Route.ρ p r

theorem inverse (hp : 20 ≤ p) (hr : r < 10*3^p) (x : State (Route.n p r)) :
    decode hp hr (encode hp hr x) = x ∧ encode hp hr (decode hp hr x) = x := by
  simp only [decode,encode,Function.comp_apply,Route.ρπ,Carry.dec_enc,Carry.enc_dec,Route.πρ,and_self]

theorem product (hp : 20 ≤ p) (hr : r < 10*3^p) (hs : 32*p ≤ s)
    (β : Dye) (x : State (Route.n p r)) :
    eval (interp (seed hp hr s) β) x =
      encode hp hr (increment _ (decode hp hr x)) := by
  obtain ⟨hh,hu⟩ := bounds p r
  have fit : (timed hp hr (depth p r)).length ≤ 2^s := by
    rw [timed_length hp hr hu]
    exact Nat.le_of_lt (room hp hs)
  have ex := Assembler.expand (assign hp hr) (hardware p r) β
    (SeedLower.emit (aligned hp hr (depth p r)) (physical p r)) (Route.π p r)
    (Assembler.base (Pitch.leaves p r (depth p r)))
    (fun g _ => SeedLower.macro_eval (aligned_ok hp hr hh hu) (terms hp hr) β g)
    (Route.ρ p r x)
  rw [Route.πρ,Assembler.base_eq,Carry.schedule,Carry.runOps,Carry.runOps,
    Carry.runOps_append,Carry.runOps_leaf,Pitch.leaves,SeedIndex.word_ok hh] at ex
  have idle : hardware p r β .nop = id := PhysicalRing.nop _ _ _
  rw [seed,Assembler.padding _ _ _ idle _ fit,timed_product,ex]
  obtain ⟨q,hq⟩ := Ring.odd_power p
  exact congrArg (Route.π p r) (Carry.rotated (assign hp hr) ⟨q,by omega⟩ (Route.ρ p r x))

theorem tower (hp : 20 ≤ p) (hr : r < 10*3^p) (hs : 32*p ≤ s) (β : Dye) :
    Tower (interp (seed hp hr s) β) :=
  Tower.base _ (encode hp hr) (decode hp hr) (fun x => (inverse hp hr x).1)
    (fun x => (inverse hp hr x).2) (product hp hr hs β)

#check product
#check tower
#print axioms aligned_ok
#print axioms onlyRing
#print axioms legal
#print axioms inverse
#print axioms product
#print axioms tower
end ReturnFocus.D300Word
