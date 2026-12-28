import D300WordPins
import AllDimensions

/- Seven equal intervals of 2^(12*p) instructions. Interval zero consists
   of R followed by idles. Additional idle slots belong to Assembler.make. -/
namespace ReturnFocus.D300Word
open ClockCycle Bridge
open Locality (Op)
open SeedLower (Task hardware)
open ShearIndex (jobWidth rootWidth)
open SeedIndex (core width rising falling)
open PaddedLeaf (leafWidth pad)
variable {p r s h : Nat}

abbrev L (p : Nat) := 3^p-1
abbrev C (p r : Nat) := core (64+r) (L p)
abbrev J (p : Nat) := 2^(2*p)
def blockSize (p : Nat) := 2^(12*p)
def depth (p r : Nat) := Nat.log2 (Route.n p r - 1) + 1

theorem depth_exact (p r j : Nat) : depth p r ≤ j ↔ Route.n p r ≤ 2^j := by
  have e := enough p r
  rw [depth,Nat.succ_le_iff,Nat.log2_lt (by omega)]
  omega

theorem bounds (p r : Nat) :
    Route.n p r ≤ 2^(depth p r) ∧ 2^(depth p r) ≤ 2 * Route.n p r := by
  have e := enough p r
  refine ⟨(depth_exact _ _ _).mp (Nat.le_refl _),?_⟩
  rw [depth,Nat.pow_succ]
  have h := Nat.log2_self_le (n:=Route.n p r-1) (by omega)
  omega

theorem capacity (hp : 20 ≤ p) : 10*3^p < 16*(2*3^p/3-64) := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 8 ≤ p)
  omega

theorem positive (hp : 20 ≤ p) : 0 < L p := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ p)
  unfold L
  omega

theorem cells (p : Nat) : L p+1 = 3^p :=
  Nat.sub_add_cancel (Nat.pow_pos (by decide))

theorem positions (p r : Nat) :
    Route.n p r = 2*3^p+64+r ∧ C p r = Route.n p r - 2 := by
  refine ⟨Reduction.width_eq _ _,?_⟩
  unfold C core L Route.n Carry.size Carry.rest
  omega

theorem widths (hp : 20 ≤ p) (hr : r < 10*3^p) (hu : 2^h ≤ 2*Route.n p r) :
    h ≤ 2*p+5 ∧ jobWidth p h ≤ 2^(8*p) ∧ C p r ≤ 2^(2*p+4) := by
  obtain ⟨e₁,e₂⟩ := positions p r
  have e₃ := SeedLower.ternary_bound p
  have e₄ := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 5 ≤ p)
  have eh : h ≤ 2*p+5 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.pow_add]
    omega
  refine ⟨eh,?_,?_⟩
  · rw [ShearIndex.jobWidth_two]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.pow_add]; omega

theorem job_pos (p h : Nat) : 0 < jobWidth p h := by
  rw [ShearIndex.jobWidth_two]; exact Nat.two_pow_pos _

theorem leaf_pos (p : Nat) : 0 < leafWidth p := by
  rw [SeedV.width_two]; exact Nat.two_pow_pos _

theorem path_pos (h : Nat) : 0 < width h := by
  rw [SeedIndex.width_two]; exact Nat.two_pow_pos _

theorem packed (hp : 20 ≤ p) (hr : r < 10*3^p) (hu : 2^h ≤ 2*Route.n p r) :
    L p * jobWidth p h ≤ blockSize p ∧
    (L p+1) * (J p * jobWidth p h) ≤ blockSize p ∧
    L p * width h * leafWidth p ≤ blockSize p ∧
    C p r * width h * leafWidth p ≤ blockSize p ∧
    leafWidth p ≤ blockSize p := by
  obtain ⟨_,e₁,e₂⟩ := widths hp hr hu
  have hm := SeedLower.ternary_bound p
  have hl := Nat.le_trans (Nat.sub_le (3^p) 1) hm
  have ht : width h * leafWidth p ≤ 2^(8*p) := by
    change rootWidth p h ≤ _
    rw [ShearIndex.jobWidth,ShearIndex.halfWidth] at e₁
    omega
  unfold blockSize
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul hl e₁)
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [cells]
    apply Nat.le_trans (Nat.mul_le_mul hm (Nat.mul_le_mul_left (J p) e₁))
    rw [J,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul hl ht)
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul e₂ ht)
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [SeedV.width_two]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room (hp : 20 ≤ p) (hs : 32*p ≤ s) : 7*blockSize p < 2^s := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3+12*p ≤ s)
  rw [Nat.pow_add] at e
  have pos := Nat.two_pow_pos (12*p)
  unfold blockSize
  omega

abbrev assign (hp : 20 ≤ p) (hr : r < 10*3^p) := Carry.baseAssign p r hr (capacity hp)
abbrev jobs (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) := ShearIndex.job (assign hp hr) h
abbrev aligned (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) := Pitch.aligned hr (capacity hp) h

abbrev patches (p r h : Nat) := rising (64+r) (L p) h (L p) (Nat.le_refl _)
abbrev lowers (p r h : Nat) := falling (64+r) (L p) h (C p r) (Nat.le_refl _)
abbrev rows (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) :=
  SeedIndex.row Op.nop (J p) (jobWidth p h) (jobs hp hr h)

def parts (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) : List (List Op) :=
  [[.ring],
   (SeedIndex.front (L p)).flatMap (jobs hp hr h),
   (List.finRange (L p+1)).flatMap (rows hp hr h),
   (patches p r h).flatMap (physical p r),
   (lowers p r h).flatMap (physical p r),
   physical p r .lowNOT,
   (BeforeAfter.beforeCode (L p)).flatMap (jobs hp hr h)]

theorem parts_length (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) :
    (parts hp hr h).map List.length =
      [1,L p * jobWidth p h,(L p+1) * (J p * jobWidth p h),
        L p * width h * leafWidth p,C p r * width h * leafWidth p,
        leafWidth p,L p * jobWidth p h] := by
  have e₁ := ShearIndex.job_length (assign hp hr) h hr
  have e₂ : L p ≤ J p := Nat.le_trans (Nat.sub_le _ _) (SeedLower.ternary_bound p)
  have e₃ := SeedIndex.row_length .nop _ (positive hp) e₂ e₁
  simp only [parts,jobs,rows,patches,lowers,List.map_cons,List.map_nil,List.length_singleton,
    SeedIndex.uniform_count _ e₁,SeedIndex.uniform_count _ e₃,
    SeedIndex.uniform_count _ (physical_length hr),List.length_finRange,
    SeedIndex.front,BeforeAfter.guarded,List.length_map,BeforeAfter.fan_length,
    SeedIndex.rising_length,SeedIndex.falling_length,physical_length hr,
    (BeforeAfter.lengths _).1]

theorem fits (hp : 20 ≤ p) (hr : r < 10*3^p) (hu : 2^h ≤ 2*Route.n p r) :
    ∀ l ∈ parts hp hr h, l.length ≤ blockSize p := by
  intro l hl
  have e := List.mem_map_of_mem (f:=List.length) hl
  rw [parts_length] at e
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := packed hp hr hu
  have e₀ : 1 ≤ blockSize p := Nat.two_pow_pos _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e|e|e
  · exact Nat.le_trans (Nat.le_of_eq e) e₀
  · exact Nat.le_trans (Nat.le_of_eq e) e₁
  · exact Nat.le_trans (Nat.le_of_eq e) e₂
  · exact Nat.le_trans (Nat.le_of_eq e) e₃
  · exact Nat.le_trans (Nat.le_of_eq e) e₄
  · exact Nat.le_trans (Nat.le_of_eq e) e₅
  · exact Nat.le_trans (Nat.le_of_eq e) e₁

theorem compact (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) :
    (parts hp hr h).flatten =
      (Assembler.base (Pitch.leaves p r h)).flatMap
        (SeedLower.emit (aligned hp hr h) (physical p r)) := by
  have he := SeedIndex.expanded_parts Op.ring Op.nop h (J p) (jobWidth p h)
    (jobs hp hr h) (physical p r)
  simp only [parts,rows,patches,lowers,List.flatten_cons,List.flatten_nil,List.singleton_append,
    List.append_nil,Assembler.base,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.flatMap_map,SeedLower.emit,Pitch.leaves]
  unfold SeedIndex.expanded at he
  unfold SeedIndex.word at he ⊢
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc] at he ⊢
  exact he.symm

def timed (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) :=
  (parts hp hr h).flatMap (pad (blockSize p))

theorem timed_length (hp : 20 ≤ p) (hr : r < 10*3^p) (hu : 2^h ≤ 2*Route.n p r) :
    (timed hp hr h).length = 7*blockSize p := by
  have aux (ls : List (List Op)) (fit : ∀ l ∈ ls, l.length ≤ blockSize p) :
      (ls.flatMap (pad (blockSize p))).length = ls.length * blockSize p := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rw [List.flatMap_cons,List.length_append,PaddedLeaf.pad_length (fit l List.mem_cons_self),
        ih (fun u h => fit u (List.mem_cons_of_mem _ h)),List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  exact aux _ (fits hp hr hu)

theorem timed_product (hp : 20 ≤ p) (hr : r < 10*3^p) (h : Nat) (β : Dye)
    (x : State (Route.n p r)) :
    Assembler.run (hardware p r) β (timed hp hr h) x =
      Assembler.run (hardware p r) β ((Assembler.base (Pitch.leaves p r h)).flatMap
        (SeedLower.emit (aligned hp hr h) (physical p r))) x := by
  rw [← compact,timed]
  generalize parts hp hr h = ls
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons,List.flatten_cons,Assembler.run_append,
        Assembler.run_append,PaddedLeaf.run_pad,ih]

#check parts_length
#check timed_product
#print axioms depth_exact
#print axioms bounds
#print axioms capacity
#print axioms positions
#print axioms widths
#print axioms packed
#print axioms room
#print axioms parts_length
#print axioms fits
#print axioms compact
#print axioms timed_length
#print axioms timed_product
end ReturnFocus.D300Word
