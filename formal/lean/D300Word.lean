import D300WordLeaves

/- Public interface to the six-section word. Tables in the decoder
   are the constant-size local tables and the 8-entry physical plan.
   Neither the full word nor a list of all jobs is indexed by reader. -/
namespace ReturnFocus.D300Word
open Locality (Op)
open ClockCycle Bridge
open PaddedLeaf (pad)
variable {p r h s : Nat}

/-- Section selector with full upper bits. Section zero contains just R. -/
def sectionAt (hp : 20 ≤ p) (hr : r < 10*3^p) (h a : Nat) : Nat → Op
  | 0 => if a = 0 then .ring else .nop
  | 1 => lineAt hp hr h FanIndex.frontJob a
  | 2 => cutAt hp hr h a
  | 3 => carryAt p r a (patchAt p r h)
  | 4 => carryAt p r a (lowerAt p r h)
  | 5 => notAt p r a
  | 6 => lineAt hp hr h FanIndex.backJob a
  | _+7 => .nop

def reader (hp : 20 ≤ p) (hr : r < 10*3^p) (i : Nat) :=
  sectionAt hp hr (depth p r) (i % blockSize p) (i / blockSize p)

def pick (ls : List (List Op)) (a q : Nat) : Op :=
  ((ls[q]?).bind (fun l => l[a]?)).getD .nop

theorem pad_at {w a : Nat} (ha : a < w) (ls : List (List Op))
    (fit : ∀ l ∈ ls, l.length ≤ w) (q : Nat) :
    ((ls.flatMap (pad w))[q*w+a]?).getD .nop = pick ls a q := by
  induction ls generalizing q with
  | nil => simp [pick]
  | cons l ls ih =>
    have len := PaddedLeaf.pad_length (fit l List.mem_cons_self)
    rw [List.flatMap_cons]
    cases q with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rwa [len]),
        PaddedLeaf.pad_read l ha]
      rfl
    | succ q =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [len]; omega),
        len,show q*w+w+a-w=q*w+a by omega]
      exact ih (fun u hu => fit u (List.mem_cons_of_mem _ hu)) q

theorem pick_eq (hp : 20 ≤ p) (hr : r < 10*3^p) (h a q : Nat) :
    pick (parts hp hr h) a q = sectionAt hp hr h a q := by
  match q with
  | 0 => cases a <;> rfl
  | 1 => exact front_at hp hr h a
  | 2 => exact cut_at hp hr h a
  | 3 => exact patches_at hr h a
  | 4 => exact lowers_at hr h a
  | 5 => exact not_at hr a
  | 6 => exact back_at hp hr h a
  | q+7 => simp only [pick,parts,List.getElem?_cons_succ,List.getElem?_nil,
      Option.bind_none,Option.getD_none,sectionAt]

theorem starts (hp : 20 ≤ p) (hr : r < 10*3^p) (q a : Nat) (ha : a < blockSize p) :
    ((timed hp hr (depth p r))[q*blockSize p+a]?).getD .nop =
      sectionAt hp hr (depth p r) a q :=
  (pad_at ha _ (fits hp hr (bounds p r).2) q).trans (pick_eq hp hr _ _ _)

theorem all_addresses (hp : 20 ≤ p) (hr : r < 10*3^p) (i : Nat) :
    ((timed hp hr (depth p r))[i]?).getD .nop = reader hp hr i := by
  have e := starts hp hr (i / blockSize p) (i % blockSize p)
    (Nat.mod_lt i (show 0 < blockSize p from Nat.two_pow_pos _))
  rw [Nat.mul_comm (i / blockSize p),Nat.div_add_mod] at e
  exact e

theorem name_eq (hp : 20 ≤ p) (hr : r < 10*3^p) (i : Fin (2^s)) :
    (seed hp hr s).name i = reader hp hr i.val :=
  all_addresses hp hr _

theorem padded (hp : 20 ≤ p) (hr : r < 10*3^p) {i : Nat}
    (hi : 7*blockSize p ≤ i) : reader hp hr i = .nop := by
  rw [← all_addresses,List.getElem?_eq_none (by rw [timed_length hp hr (bounds p r).2]; exact hi)]
  rfl

theorem valid (hp : 20 ≤ p) (hr : r < 10*3^p) (i : Nat) :
    OpCodes.legal (reader hp hr i) ∧ (reader hp hr i = .ring ↔ i = 0) := by
  have e := legal hp hr (s:=i) ⟨i,Hierarchy.linear i⟩
  rw [name_eq] at e
  exact e

/-- An explicit physical seed for every admissible parameter and coloring.
    No reader-depth or clock-compilation premise occurs. -/
theorem initial (hp : 20 ≤ p) (hr : r < 10*3^p) (hs : 32*p ≤ s) :
    let P := seed hp hr s
    P.act = SeedLower.hardware p r ∧
    (∀ i, P.name i = reader hp hr i.val) ∧
    (∀ i, OpCodes.legal (P.name i) ∧ (P.name i = .ring ↔ i.val = 0)) ∧
    (∀ x, decode hp hr (encode hp hr x) = x ∧ encode hp hr (decode hp hr x) = x) ∧
    (∀ β x, eval (interp P β) x = encode hp hr (increment _ (decode hp hr x))) ∧
    ∀ β, Tower (interp P β) :=
  ⟨rfl,name_eq hp hr,legal hp hr,inverse hp hr,product hp hr hs,tower hp hr hs⟩

#check starts
#check all_addresses
#check initial
#print axioms pad_at
#print axioms pick_eq
#print axioms starts
#print axioms all_addresses
#print axioms name_eq
#print axioms padded
#print axioms valid
#print axioms initial
end ReturnFocus.D300Word
