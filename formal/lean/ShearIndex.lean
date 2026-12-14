import ShearRoute
import PaddedLeaf

/-!
Indexing a fixed-size shear job all the way to hardware.
The fields are [one of two pulses] [one of eight roots] [guard path]
[12-bit local gate slot] [(2*p+9)-bit routed-op slot]. The cost of a Boolean
formula recognizing the resulting opcode is NOT asserted here.
-/
namespace ReturnFocus.ShearIndex
open Locality
open Invariant (Ordinary)
open SeedLower (Job hardware)
open BeforeAfter (Site Shear Mode)
open Carry (Data Four size)
open CarryLeaf (Selector Away)
open SeedIndex (width uniform_count uniform_hit)
open Bridge (Dye)
variable {p r h n k : Nat}

open PaddedLeaf

/-! A deterministic 4+2+1 pin assignment. The helper terminals 0,1,2
are physical auxiliary inputs, never constants. -/

open CarryLeaf.Quad (aux aux_get)
open ShearGate (pos low high off_aux off_other auxNeed cellNeed)

def second (hk : 3 ≤ k) (j : Fin k) : Fin k :=
  if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

def spare (hk : 3 ≤ k) (j : Nat) : Fin k :=
  if j = 2 then ⟨1,by omega⟩ else ⟨2,by omega⟩

theorem spare_aux (hk : 3 ≤ k) (j : Fin k) :
    j ≠ second hk j ∧ j ≠ spare hk j.val ∧ second hk j ≠ spare hk j.val := by
  unfold second spare
  split <;> split <;> simp only [Ne,Fin.ext_iff] <;> omega

theorem aux_inj (n : Nat) : Function.Injective (@aux k n) := by
  intro i j e
  have he := congrArg Fin.val e
  exact Fin.ext he

def single (a : Carry.Assign k n) (hs : 3 ≤ k) (m : Nat) (g : Shear n) (j : Fin k) :
    Selector (pos k g) :=
  ⟨aux n j,aux n (second hs j),off_aux _ g,off_aux _ g,
    (aux_inj n).ne (spare_aux hs j).1,fun q => if auxNeed a m g j then q.1 else true⟩

def unused (hs : 3 ≤ k) (g : Shear n) : Selector (pos k g) :=
  ⟨aux n ⟨0,by omega⟩,aux n ⟨1,by omega⟩,off_aux _ g,off_aux _ g,
    (aux_inj n).ne (Fin.ne_of_val_ne (by dsimp; decide)),fun _ => true⟩

def cell (hs : 3 ≤ k) (m : Nat) (g : Shear n) (i : Site n) : Selector (pos k g) :=
  if h : cellNeed m g i = true then
    let h' := (ShearGate.cell_off _ _ _).mp h
    let off := off_other k g i h'.1 h'.2.1
    ⟨low k i,high k i,off.1,off.2,ShearGate.distinct k i i,Carry.nonzero⟩
  else unused hs g

def select (a : Carry.Assign k n) (hs : 3 ≤ k) (m : Nat) (g : Shear n) (j : Nat) :
    Selector (pos k g) :=
  if h : j < k then single a hs m g ⟨j,h⟩
  else if h : j < k+(n+1) then cell hs m g ⟨j-k,by omega⟩
  else unused hs g

theorem select_ok (a : Carry.Assign k n) (hs : 3 ≤ k) (m : Nat) (g : Shear n) (j : Nat)
    (d : Data k n) :
    let c := select a hs m g j
    c.f (c.pair (Carry.pack d)) = (ShearGate.block a m g).readAt j d := by
  dsimp only
  rw [select,Carry.Block.readAt]
  by_cases h : j < k
  · rw [dite_eq_left h,dite_eq_left (by omega : j < k+(n+1))]
    change _ = ShearGate.tests a m g d ((⟨j,h⟩ : Fin k).castAdd (n+1))
    simp only [single,Selector.pair,aux_get,ShearGate.tests,Carry.join,Fin.addCases_left]
  rw [dite_eq_right h]
  by_cases hu : j < k+(n+1)
  · let i : Site n := ⟨j-k,by omega⟩
    rw [dite_eq_left hu,dite_eq_left hu]
    have he : (⟨j,hu⟩ : Fin (k+(n+1))) = i.natAdd k :=
      Fin.ext (by simp only [i,Fin.val_natAdd]; omega)
    rw [he]
    change (cell hs m g i).f ((cell hs m g i).pair (Carry.pack d)) =
      ShearGate.tests a m g d (i.natAdd k)
    simp only [ShearGate.tests,Carry.join,Fin.addCases_right,cell]
    split
    next _ => simp only [Selector.pair,ShearGate.low_get,ShearGate.high_get]
    next _ => rfl
  · rw [dite_eq_right hu,dite_eq_right hu]
    rfl

theorem select_dirty (a : Carry.Assign k n) (hs : 3 ≤ k) (m : Nat) (g : Shear n) (j : Nat) :
    let c := select a hs m g j
    let d := aux n (spare hs j)
    c.a ≠ d ∧ c.b ≠ d := by
  dsimp only
  rw [select]
  split
  next h =>
    have e := spare_aux hs ⟨j,h⟩
    exact ⟨(aux_inj n).ne e.2.1,(aux_inj n).ne e.2.2⟩
  next h =>
    have hs' : spare hs j = ⟨2,by omega⟩ := by
      unfold spare; rw [ite_eq_right (by omega)]
    rw [hs']
    have pad : (unused hs g).a ≠ aux n ⟨2,by omega⟩ ∧
        (unused hs g).b ≠ aux n ⟨2,by omega⟩ :=
      ⟨(aux_inj n).ne (Fin.ne_of_val_ne (by dsimp; decide)),
       (aux_inj n).ne (Fin.ne_of_val_ne (by dsimp; decide))⟩
    split
    · unfold cell
      split
      · exact ShearGate.aux_diff _ _
      · exact pad
    · exact pad

theorem dirty_away (a : Carry.Assign k n) (hs : 3 ≤ k) (m : Nat) (g : Shear n) (j : Nat) :
    Away (select a hs m g j).pos (aux n (spare hs j)) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [Selector.pos,Fin.addCases_left]; exact off_aux _ g i
  | right i =>
    rw [Selector.pos,Fin.addCases_right,Selector.extra]
    split
    · exact (select_dirty _ _ _ _ _).1
    · exact (select_dirty _ _ _ _ _).2

/-! Expand every letter using a four-input lookup table (the frame
and the two-bit predicate), followed by a renaming of at most seven
pins.  No search over assignments or existing scripts is required. -/

abbrev Assign (p r : Nat) := Carry.Assign (64+r) (3^p-1)
abbrev Operand (p r : Nat) := Data (64+r) (3^p-1)
abbrev Sh (p : Nat) := Shear (3^p-1)
theorem enough (r : Nat) : 3 ≤ 64+r := by omega

section
variable (a : Assign p r) (m : Nat) (g : Sh p)

def gates (l : Guard.Letter Four) : Gates p r :=
  PinnedLeaf.installed (ShearGate.layout a m g) l.2 (select a (enough r) m g l.1)
    (aux _ (spare (enough r) l.1))

theorem gates_length (l : Guard.Letter Four) : (gates a m g l).length ≤ 2496 :=
  PinnedLeaf.installed_length _ _ _ _ (by decide)

theorem gates_valid (l : Guard.Letter Four) : ∀ u ∈ gates a m g l, u.Valid :=
  PinnedLeaf.installed_valid _ _ _ _ (dirty_away a _ m g l.1)

theorem gates_ok (l : Guard.Letter Four) (d : Operand p r) :
    Borrow.run (gates a m g l) (Carry.pack d) =
      Carry.pack ((ShearGate.block a m g).run [l] d) :=
  PinnedLeaf.installed_run (ShearGate.layout a m g) l.1 l.2 _ _
    (dirty_away a (enough r) m g l.1) (select_ok a _ m g l.1) Leaf.four_inj d

def letter (l : Guard.Letter Four) := render p r (gates a m g l)

theorem letter_length (hr : r < 10*3^p) (l : Guard.Letter Four) :
    (letter a m g l).length = leafWidth p :=
  render_length hr _ (gates_length a m g l)

theorem word_ok (v : Guard.Word Four) (β : Dye) (d : Operand p r) :
    Assembler.run (hardware p r) β (v.flatMap (letter a m g)) (Route.π p r (Carry.pack d)) =
      Route.π p r (Carry.pack ((ShearGate.block a m g).run v d)) := by
  induction v generalizing d with
  | nil => rfl
  | cons l v ih =>
    rw [List.flatMap_cons,Assembler.run_append,letter,
      render_ok _ _ _ (gates_valid a m g l),gates_ok,ih]
    rfl

def root (h : Nat) (v : Guard.Frame Four) :=
  (Guard.tree v h 0).flatMap (letter a m g)

def rootWidth (p h : Nat) := width h * leafWidth p

theorem root_length (h : Nat) (hr : r < 10*3^p) (v : Guard.Frame Four) :
    (root a m g h v).length = rootWidth p h := by
  rw [root,uniform_count _ (letter_length a m g hr),Guard.tree_length]
  rfl

theorem forest_eq (h : Nat) (vs : List (Guard.Frame Four)) :
    vs.flatMap (root a m g h) = (Guard.forest h vs).flatMap (letter a m g) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,ih,Guard.forest,List.flatMap_append]
    rfl

def halfWidth (p h : Nat) := 8 * rootWidth p h

def half (h : Nat) :=
  pad (halfWidth p h) ((ShearGate.frames g.sign).flatMap (root a m g h))

theorem half_length (h : Nat) (hr : r < 10*3^p) :
    (half a m g h).length = halfWidth p h := by
  apply pad_length
  rw [uniform_count _ (root_length a m g h hr),ShearGate.frame_length]
  exact Nat.mul_le_mul_right _ (by decide : 6 ≤ 8)

theorem half_ord (h : Nat) : ∀ u ∈ half a m g h, Ordinary u := by
  apply pad_ord
  rw [forest_eq]
  exact flat_ord _ _ (fun _ _ => render_ord _ _ _)

theorem half_ok (hh : Route.n p r ≤ 2^h) (β : Dye) (d : Operand p r) :
    Assembler.run (hardware p r) β (half a m g h) (Route.π p r (Carry.pack d)) =
      Route.π p r (Carry.pack (ShearGate.step a m g d)) := by
  have hq : 64+r+(3^p-1+1) ≤ 2^h := by
    unfold Route.n Carry.size Carry.rest at hh
    omega
  rw [half,run_pad,forest_eq,word_ok,Carry.Block.run_eq,Guard.forest_semantics,
    Carry.Block.good_ones _ _ _ hq,ShearGate.frame_ok]
  have localEq := ShearGate.local_ok a m g d
  unfold ShearGate.step
  rw [← localEq,ShearGate.localAction]
  change Route.π p r (Carry.pack ((ShearGate.block a m g).put d
    (if Carry.ones (ShearGate.tests a m g d) then _ else _))) = _
  split
  · rfl
  · rw [Carry.Block.keep]

end

/-! Two equal halves. For .opened the second half is idle; for .first,
it is the inverse shear controlled by one additional edge. -/

def phase (a : Assign p r) (h : Nat) (j : Job p) (s : Bool) : List Op :=
  match j.1 with
  | .opened => if s then List.replicate (halfWidth p h) Op.nop
    else half a (3^p-1+1) j.2 h
  | .first c => if s then half a (c.val+1) (ShearGate.rev j.2) h
    else half a c.val j.2 h

def job (a : Assign p r) (h : Nat) (j : Job p) :=
  phase a h j false ++ phase a h j true

def jobWidth (p h : Nat) := 2 * halfWidth p h

theorem phase_length (a : Assign p r) (h : Nat) (hr : r < 10*3^p) (j : Job p) (s : Bool) :
    (phase a h j s).length = halfWidth p h := by
  rw [phase]
  split <;> split
  · exact List.length_replicate
  all_goals exact half_length _ _ _ _ hr

theorem phase_ord (a : Assign p r) (h : Nat) (j : Job p) (s : Bool) :
    ∀ u ∈ phase a h j s, Ordinary u := by
  rw [phase]
  split <;> split
  · exact idle_ord _
  all_goals exact half_ord _ _ _ _

theorem job_length (a : Assign p r) (h : Nat) (hr : r < 10*3^p) (j : Job p) :
    (job a h j).length = jobWidth p h := by
  rw [job, List.length_append, phase_length _ _ hr, phase_length _ _ hr,jobWidth,Nat.two_mul]

theorem jobWidth_two (p h : Nat) : jobWidth p h = 2^(2*h+2*p+25) := by
  rw [jobWidth,halfWidth,rootWidth,SeedIndex.width_two,leafWidth,AlignedRoute.d,
    show 2*h+2*p+25 = 1+(3+(2*h+(12+(2*p+9)))) by omega,
    Nat.pow_add _ 1, Nat.pow_add _ 3, Nat.pow_add _ (2*h), Nat.pow_add _ 12]

theorem job_ord (a : Assign p r) (h : Nat) (j : Job p) :
    ∀ u ∈ job a h j, Ordinary u := by
  intro u hu
  rcases List.mem_append.mp hu with hv|hv
  · exact phase_ord a h j false u hv
  · exact phase_ord a h j true u hv

theorem job_ok (a : Assign p r) (hh : Route.n p r ≤ 2^h) (j : Job p)
    (β : Dye) (x : ClockCycle.State (Route.n p r)) :
    Assembler.run (hardware p r) β (job a h j) (Route.π p r x) =
      Route.π p r (BeforeAfter.emit a j x) := by
  suffices hjob : ∀ d : Operand p r,
      Assembler.run (hardware p r) β (job a h j) (Route.π p r (Carry.pack d)) =
        Route.π p r (Carry.pack (BeforeAfter.write d
          (BeforeAfter.act j.1 j.2 (BeforeAfter.load a d)))) by
    have hv := hjob (Carry.unpack x)
    rw [Carry.pack_unpack] at hv
    exact hv
  intro d
  rcases j with ⟨u,g⟩
  rw [job, Assembler.run_append]
  cases u with
  | opened =>
    change Assembler.run _ _ (List.replicate _ Op.nop)
      (Assembler.run _ _ (half a (3^p-1+1) g h) _) = _
    rw [idle_run,half_ok _ _ _ hh,ShearGate.step_open]
  | first c =>
    change Assembler.run _ _ (half a (c.val+1) (ShearGate.rev g) h)
      (Assembler.run _ _ (half a c.val g h) _) = _
    rw [half_ok _ _ _ hh,half_ok _ _ _ hh,ShearGate.step_first]

theorem shears (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hh : Route.n p r ≤ 2^h) {E : Nat} (he : 2*h+2*p+25 ≤ E*p) :
    SeedLower.Shears E hr hc (job (Carry.baseAssign p r hr hc) h) := by
  intro j
  refine ⟨?_,job_ord _ _ _,job_ok _ hh _⟩
  rw [job_length _ _ hr,jobWidth_two]
  exact Nat.pow_le_pow_right (by decide) he

theorem shears7 (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hp : 35 ≤ p) (hh : Route.n p r ≤ 2^h) (hu : 2^h ≤ 2 * Route.n p r) :
    SeedLower.Shears 7 hr hc (job (Carry.baseAssign p r hr hc) h) := by
  have ht : h ≤ 2*p+5 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have h1 := SeedLower.ternary_bound p
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 3) hp
    unfold Route.n Carry.size Carry.rest at hu
    rw [Nat.pow_add]
    omega
  exact shears hr hc hh (by omega)

/-! The decoder.  Each gate slot has a closed expression in fields
(s,q,t,i,z); in particular, it never indexes a constructed shear job.
Only constants (the six frames, at most 2496 local gates) are indexed. -/

open Decoder (Path ordinal predicate label)
open AlignedRoute (lookup)
variable {i z q : Nat}

def within (p : Nat) (t : Path) (i z : Nat) :=
  ordinal t * leafWidth p + (i * 2^(AlignedRoute.d p) + z)

def address (p : Nat) (s : Bool) (q : Nat) (t : Path) (i z : Nat) :=
  (if s then halfWidth p t.length else 0) +
    (q * rootWidth p t.length + within p t i z)

def pinAt (a : Assign p r) (m : Nat) (g : Sh p) (v : Guard.Frame Four)
    (t : Path) (i : Nat) : AlignedRoute.Slot p r :=
  let c := select a (enough r) m g (predicate t)
  let d := aux _ (spare (enough r) (predicate t))
  ((Leaf.lower (Leaf.gated Leaf.four (label v t) c.f))[i]?).map (CarryLeaf.rename (c.pin d))

def halfAt (a : Assign p r) (m : Nat) (g : Sh p) (q : Nat) (t : Path) (i : Nat) :
    AlignedRoute.Slot p r :=
  match (ShearGate.frames g.sign)[q]? with
  | none => none
  | some v => pinAt a m g v t i

def gateAt (a : Assign p r) (j : Job p) (s : Bool) (q : Nat) (t : Path) (i : Nat) :
    AlignedRoute.Slot p r :=
  match j.1 with
  | .opened => if s then none else halfAt a (3^p-1+1) j.2 q t i
  | .first c => if s then halfAt a (c.val+1) (ShearGate.rev j.2) q t i
    else halfAt a c.val j.2 q t i

theorem within_lt (t : Path) (hi : i < 2^12) (hz : z < 2^(AlignedRoute.d p)) :
    within p t i z < rootWidth p t.length :=
  SeedIndex.prior (show i * 2^(AlignedRoute.d p)+z < leafWidth p from SeedIndex.prior hz hi)
    (SeedIndex.ordinal_lt t)

theorem address_lt (s : Bool) (hq : q < 8) (t : Path)
    (hi : i < 2^12) (hz : z < 2^(AlignedRoute.d p)) :
    address p s q t i z < jobWidth p t.length := by
  have e : q * rootWidth p t.length + within p t i z < halfWidth p t.length :=
    SeedIndex.prior (within_lt t hi hz) hq
  rw [address,jobWidth]
  split <;> omega

theorem root_read (a : Assign p r) (hr : r < 10*3^p) (m : Nat) (g : Sh p)
    (v : Guard.Frame Four) (t : Path) (hi : i < 2^12) (hz : z < 2^(AlignedRoute.d p)) :
    (root a m g t.length v)[within p t i z]? = some (lookup p r (pinAt a m g v t i) z) := by
  rw [root,within,uniform_hit _ (letter_length a m g hr) _ (Decoder.tree_address v t 0)
    (show i * 2^(AlignedRoute.d p)+z < leafWidth p from SeedIndex.prior hz hi),
    Nat.zero_add,letter,render_read hr _ hi hz,opAt]
  apply congrArg (fun y : AlignedRoute.Slot p r => some (lookup p r y z))
  exact PinnedLeaf.installed_at (ShearGate.layout a m g) (label v t)
    (select a (enough r) m g (predicate t)) (aux _ (spare (enough r) (predicate t))) i

theorem half_read (a : Assign p r) (hr : r < 10*3^p) (m : Nat) (g : Sh p)
    (hq : q < 8) (t : Path) (hi : i < 2^12) (hz : z < 2^(AlignedRoute.d p)) :
    (half a m g t.length)[q * rootWidth p t.length + within p t i z]? =
      some (lookup p r (halfAt a m g q t i) z) := by
  have hd := within_lt t hi hz
  rw [half,halfWidth,pad_read _ (SeedIndex.prior hd hq),halfAt]
  cases he : (ShearGate.frames g.sign)[q]? with
  | none =>
    have hl := List.getElem?_eq_none_iff.mp he
    have out : ((ShearGate.frames g.sign).flatMap (root a m g t.length)).length ≤
        q * rootWidth p t.length + within p t i z := by
      rw [uniform_count _ (root_length a m g t.length hr)]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hl) (Nat.le_add_right _ _)
    rw [List.getElem?_eq_none out]
    rfl
  | some v =>
    rw [uniform_hit _ (root_length a m g t.length hr) _ he hd,root_read a hr m g v t hi hz]
    rfl

theorem phase_read (a : Assign p r) (hr : r < 10*3^p) (j : Job p) (s : Bool)
    (hq : q < 8) (t : Path) (hi : i < 2^12) (hz : z < 2^(AlignedRoute.d p)) :
    (phase a t.length j s)[q * rootWidth p t.length + within p t i z]? =
      some (lookup p r (gateAt a j s q t i) z) := by
  rcases j with ⟨u,g⟩
  cases u <;> cases s <;> simp only [phase,gateAt,ite_true,Bool.false_eq_true,ite_false]
  · exact half_read a hr _ _ hq t hi hz
  · have e : q * rootWidth p t.length + within p t i z < halfWidth p t.length :=
      SeedIndex.prior (within_lt t hi hz) hq
    rw [List.getElem?_replicate,ite_eq_left e]
    rfl
  · exact half_read a hr _ _ hq t hi hz
  · exact half_read a hr _ _ hq t hi hz

theorem job_read (a : Assign p r) (hr : r < 10*3^p) (j : Job p) (s : Bool)
    (hq : q < 8) (t : Path) (hi : i < 2^12) (hz : z < 2^(AlignedRoute.d p)) :
    (job a t.length j)[address p s q t i z]? = some (lookup p r (gateAt a j s q t i) z) := by
  have e : q * rootWidth p t.length + within p t i z < halfWidth p t.length :=
    SeedIndex.prior (within_lt t hi hz) hq
  rw [job,address]
  cases s with
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true), Nat.zero_add,
      List.getElem?_append_left (by rw [phase_length _ _ hr]; exact e)]
    exact phase_read a hr j false hq t hi hz
  | true =>
    rw [ite_eq_left rfl,List.getElem?_append_right (by rw [phase_length _ _ hr]; omega),
      phase_length _ _ hr,Nat.add_sub_cancel_left]
    exact phase_read a hr j true hq t hi hz

#print axioms select_ok
#print axioms dirty_away
#print axioms gates_ok
#print axioms half_ok
#print axioms job_length
#print axioms jobWidth_two
#print axioms job_ord
#print axioms job_ok
#print axioms shears7
#print axioms address_lt
#print axioms job_read
end ReturnFocus.ShearIndex
