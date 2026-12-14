import Synthesis
import Field
import ShearIndex
import SeedV

/- A single, concrete choice of the seed word, including idle slots.
   To prove bounded degree it is enough to read its four regions with
   a uniform finite-state polynomial-time scan. The word is not an
   existentially selected black box. -/
namespace ReturnFocus.Pitch
open ClockCycle
open ReturnFocus Bridge SeedLower ScanKit Invariant Locality
open scoped Classical
variable {p r n h a B C k U : Nat}

abbrev span (p : Nat) := 2^(2*p)
abbrev height (p h : Nat) := ShearIndex.jobWidth p h
abbrev breadth (p : Nat) := PaddedLeaf.leafWidth p
abbrev jobs (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) (h : Nat) :=
  ShearIndex.job (Carry.baseAssign p r hr hc) h
abbrev leaves (p r h : Nat) := SeedIndex.word (64+r) (3^p-1) h
abbrev aligned (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) (h : Nat) :=
  SeedIndex.align Op.nop ((span p-(3^p-1))*height p h) (jobs hr hc h)
def stream (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) (h : Nat) :=
  SeedIndex.expanded Op.ring Op.nop h (span p) (height p h) (jobs hr hc h) (SeedV.v p r)

theorem expanded (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) (h : Nat) :
    (Assembler.base (leaves p r h)).flatMap (emit (aligned hr hc h) (SeedV.v p r)) =
      stream hr hc h := by
  simp only [Assembler.base,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.flatMap_map,emit,List.append_nil,List.singleton_append,
    stream,SeedIndex.expanded,aligned,leaves]

theorem height_le (hp : 165 ≤ p) (hr : r < 10*3^p) (hu : 2^h ≤ 2*Route.n p r) :
    h ≤ 2*p+5 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have h1 := ternary_bound p
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 5 ≤ p)
  unfold Route.n Carry.size Carry.rest at hu
  rw [Nat.pow_add]
  omega

theorem pad_form {m : Nat} (e : Nat) (g : SeedIndex.Job m → List Op) (j : SeedIndex.Job m) :
    ∃ t ≤ e, SeedIndex.align Op.nop e g j = g j ++ List.replicate t Op.nop := by
  rcases j with ⟨mode,j⟩
  cases mode with
  | opened => exact ⟨0,Nat.zero_le _,rfl⟩
  | first c =>
    by_cases h : j.dst = BeforeAfter.rot c 0
    · exact ⟨e,Nat.le_refl _,by simp [SeedIndex.align,h]⟩
    · exact ⟨0,Nat.zero_le _,by simp [SeedIndex.align,h]⟩

theorem align_ok (hp : 165 ≤ p) (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (hh : Route.n p r ≤ 2^h) (hu : 2^h ≤ 2*Route.n p r) :
    Shears 10 hr hc (aligned hr hc h) := by
  have hq := ShearIndex.shears7 hr hc (by omega) hh hu
  let e := (span p-(3^p-1))*height p h
  have hm : e ≤ 2^(9*p) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le (span p) (3^p-1)))
    rw [height,ShearIndex.jobWidth_two,span,← Nat.pow_add]
    have ht := height_le hp hr hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : 2^(7*p) + e ≤ 2^(10*p) := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7*p ≤ 9*p)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9*p+1 ≤ 10*p)
    rw [Nat.pow_succ] at h2
    omega
  intro j
  obtain ⟨hj,ho,he⟩ := hq j
  change (jobs hr hc h j).length ≤ _ at hj
  obtain ⟨d,hd,hd'⟩ := pad_form e (jobs hr hc h) j
  change aligned hr hc h j = _ at hd'
  rw [hd']
  refine ⟨by rw [List.length_append,List.length_replicate]; omega,?_,?_⟩
  · intro u h'
    exact (List.mem_append.mp h').elim (ho u) (PaddedLeaf.idle_ord _ _)
  · intro β x
    rw [Assembler.run_append,PaddedLeaf.idle_run]
    exact he β x

def Tape (n k B : Nat) (l : List Op) :=
  ∀ x : State n → Nat, Field k x → SmallNat x → ∀ test : Op → Bool,
    Cheap B (fun z => test ((l[x z]?).getD .nop))

def Slots {X : Type} (n B U : Nat) (l : List X) (g : X → List Op) :=
  ∀ x : State n → Nat, Field 25 x → SmallNat x → ∀ test : Op → Bool,
    Cheap B (fun z => test ((SeedIndex.slot U l g (x z)).getD .nop))

theorem slots_tape {X : Type} {l : List X} {g : X → List Op}
    (h : Slots n B U l g) (hu : 0 < U) (hl : ∀ a, (g a).length = U)
    (hk : k ≤ 25) : Tape n k B (l.flatMap g) := by
  intro x hx hs test
  exact (h x (hx.raise hk) hs test).congr (fun z => by
    rw [SeedIndex.slot_read g hl hu])

def joinCost (k B C : Nat) := ((k+6+B+1)+(k+6+C+1)+1)

theorem append {l w : List Op} (e : Fin n) (h : l.length < 2^n)
    (hl : Tape n k B l) (hw : Tape n (k+6) C w) :
    Tape n k (joinCost k B C) (l ++ w) := by
  intro x hx hs test
  have hc : Field 0 (fun _ : State n => l.length) := Field.const _
  have hf : SmallNat (fun _ : State n => l.length) := fun _ => h
  have hq := hx.lt hc e hs hf
  have hsub := hx.sub hc e hs hf
  rw [Nat.max_zero] at hq hsub
  apply (hq.split (hl x hx hs test) (hw _ hsub (hs.sub _) test)).congr
  intro z
  by_cases hj : x z < l.length
  · simp [hj,List.getElem?_append_left hj]
  · simp [hj,List.getElem?_append_right (Nat.le_of_not_lt hj)]

theorem ring_tape (e : Fin n) : Tape n 1 7 [.ring] := by
  intro x hx hs test
  have hf : SmallNat (fun _ : State n => 1) := fun _ =>
    Nat.lt_of_le_of_lt (by have := e.isLt; omega : 1 ≤ n) (Hierarchy.linear n)
  have hq := hx.lt (Field.const (B:=0) 1) e hs hf
  obtain ⟨A,ha,he⟩ := hq
  refine ⟨{ A with out := fun y => if A.out y then test Op.ring else test Op.nop },ha,?_⟩
  intro z
  change (if Decoder.answer A z then test Op.ring else test Op.nop) = _
  rw [he]
  cases h : x z <;> simp [h]

def Four (B n p r h : Nat) (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :=
  let m := 3^p-1
  let u := height p h
  let g := jobs hr hc h
  Slots n B u (SeedIndex.front m) g ∧
  Slots n B (span p*u) (List.finRange (m+1)) (SeedIndex.row Op.nop (span p) u g) ∧
  Slots n B (breadth p) (leaves p r h) (SeedV.v p r) ∧
  Slots n B u (BeforeAfter.beforeCode m) g

def total (B : Nat) := joinCost 1 7 (joinCost 7 B (joinCost 13 B (joinCost 19 B B)))

theorem read_all {hr : r < 10*3^p} {hc : 10*3^p < 16*(2*3^p/3-64)}
    (hp : 165 ≤ p) (e : Fin n) (hf : Four B n p r h hr hc)
    (hs : (stream hr hc h).length < 2^n) :
    Tape n 1 (total B) (stream hr hc h) := by
  have mpos : 0 < 3^p-1 := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ p)
    omega
  have hm : 3^p-1 ≤ span p := Nat.le_trans (Nat.sub_le _ _) (ternary_bound _)
  have hu : 0 < height p h := by rw [height, ShearIndex.jobWidth_two]; exact Nat.two_pow_pos _
  have hv : 0 < breadth p := by rw [breadth,SeedV.width_two]; exact Nat.two_pow_pos _
  have hj : 0 < span p * height p h := Nat.mul_pos (Nat.two_pow_pos _) hu
  have hg := ShearIndex.job_length (Carry.baseAssign p r hr hc) h hr
  have hl := SeedIndex.row_length Op.nop _ mpos hm hg
  obtain ⟨h1,h2,h3,h4⟩ := hf
  rw [stream,SeedIndex.expanded_parts] at hs ⊢
  simp only [List.length_cons,List.length_append] at hs
  apply append e (by change 1 < 2^n; omega) (ring_tape e)
  apply append e (by omega) (slots_tape h1 hu hg (by decide))
  apply append e (by omega) (slots_tape h2 hj hl (by decide))
  apply append e (by unfold leaves; omega) (slots_tape h3 hv (SeedV.length hr) (by decide))
  exact slots_tape h4 hu hg (by decide)

theorem stream_size (hp : 165 ≤ p) (hr : r < 10*3^p)
    (hc : 10*3^p < 16*(2*3^p/3-64)) (hh : Route.n p r ≤ 2^h)
    (hu : 2^h ≤ 2*Route.n p r) (hn : 32*p ≤ n) (hw : Reduction.GoodCarry p r (leaves p r h)) :
    (stream hr hc h).length < 2^n := by
  have hq := align_ok hp hr hc hh hu
  have ht := SeedV.terms hr (by omega) (by decide : 3 ≤ 10)
  have hlen : (Assembler.base (leaves p r h)).length ≤ 2^(14+6*p) := by
    have h1 := hw.1
    have h2 := Carry.carry_budget_bound p r hr hc
    simp only [Assembler.base,List.length_cons,List.length_append,List.length_map,List.length_nil]
    omega
  rw [← expanded]
  apply Nat.lt_of_le_of_lt (Wiring.flat_length _ _ _ (size_macro hq ht))
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hlen)
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- The hypotheses are pure address predicates with no action or
    simulation assertions. The same cost B is required across all p. -/
def Readers (B : Nat) :=
  ∀ (p r h n : Nat), 165 ≤ p → ∀ (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)),
    32*p ≤ n → Route.n p r ≤ 2^h → 2^h ≤ 2*Route.n p r → h ≤ 2*p+5 →
    Four B n p r h hr hc

def K (B : Nat) := 3*total B+2

theorem seed (read : Readers B) (D : Nat) : Accessible (K B) 10 32 D := by
  intro p r a hp hs _ hr hc
  have hp' : 165 ≤ p := by unfold Hierarchy.lower at hp; omega
  obtain ⟨h,hh,hu,hw⟩ := SeedIndex.regular (64+r) (3^p-1)
  refine ⟨leaves p r h,aligned hr hc h,SeedV.v p r,hw,align_ok hp' hr hc hh hu,
    SeedV.terms hr (by omega) (by decide),?_⟩
  have l := stream_size hp' hr hc hh hu hs hw
  have e : Fin (Hierarchy.s a) := ⟨0,by omega⟩
  have f := read _ _ _ _ hp' hr hc hs hh hu (height_le hp' hr hu)
  have q := read_all hp' e f l
  rw [expanded]
  apply ScanKit.simple (B:=total B)
  intro g
  exact q _ (Field.clock _) (ClockCycle.value_lt _) (fun u => decide (u = g))

theorem bounded (read : Readers B) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  Synthesis.remaining _ _ _ (by decide) (by decide) (seed read _)

#print axioms stream_size
#print axioms seed
#check bounded
#print axioms bounded
#print axioms expanded
#print axioms align_ok
#print axioms append
#print axioms read_all
end ReturnFocus.Pitch
