import BeforeAfter
import Decoder

/- A regular carry stream. The proof constructs the same kind of witness
   as Reduction.GoodCarry, using only Carry's vocabulary. Padding is done
   by true predicates INSIDE Guard.tree, never an invented Leaf.nop.
   The final one-wire NOT is a single genuine Leaf. Physical code padding
   and the full opcode selector are separate obligations. -/
namespace ReturnFocus.SeedIndex
open ReturnFocus.Carry
variable {k m t i h j : Nat}

abbrev core (k m : Nat) := k + (m+m)
def width (h : Nat) := 2^h * 2^h

theorem width_two (h : Nat) : width h = 2^(2*h) := by
  rw [width,← Nat.pow_add,Nat.two_mul]

def patchWord (k h : Nat) (i : Fin m) : List (Leaf k m) :=
  (Guard.tree patchFrame h 0).map (Leaf.four i)

def win (k m i : Nat) (hi : i+1 ≤ core k m) : Window (size k m) :=
  ⟨i,⟨i+2,by unfold size rest core at *; omega⟩,Nat.lt_succ_self _⟩

def lowerWord (k m h i : Nat) (hi : i+1 ≤ core k m) : List (Leaf k m) :=
  (Guard.tree carryFrame h 0).map (Leaf.three (win k m i hi))

theorem patch_length (k h : Nat) (i : Fin m) : (patchWord k h i).length = width h := by
  rw [patchWord,List.length_map,Guard.tree_length,width]

theorem lower_length (hi : i+1 ≤ core k m) :
    (lowerWord k m h i hi).length = width h := by
  rw [lowerWord,List.length_map,Guard.tree_length,width]

def rising (k m h : Nat) : (t : Nat) → t ≤ m → List (Leaf k m)
  | 0, _ => []
  | t+1, ht => rising k m h t (Nat.le_of_lt ht) ++ patchWord k h ⟨t,ht⟩

def falling (k m h : Nat) : (t : Nat) → t ≤ core k m → List (Leaf k m)
  | 0, _ => []
  | t+1, ht => lowerWord k m h t ht ++ falling k m h t (Nat.le_of_lt ht)

def word (k m h : Nat) : List (Leaf k m) :=
  rising k m h m (Nat.le_refl _) ++
    (falling k m h (core k m) (Nat.le_refl _) ++ [.lowNOT])

theorem rising_length (ht : t ≤ m) :
    (rising k m h t ht).length = t * width h := by
  induction t with
  | zero => simp [rising]
  | succ t ih =>
    rw [rising,List.length_append,ih,patch_length,Nat.succ_mul]

theorem falling_length (ht : t ≤ core k m) :
    (falling k m h t ht).length = t * width h := by
  induction t with
  | zero => simp [falling]
  | succ t ih =>
    rw [falling,List.length_append,ih,lower_length,Nat.succ_mul,Nat.add_comm]

theorem word_length (k m h : Nat) :
    (word k m h).length = (m + core k m)*width h + 1 := by
  rw [word,List.length_append,List.length_append,rising_length,falling_length,
    List.length_singleton,Nat.add_mul m (core k m),Nat.add_assoc]

theorem rising_ok (hh : size k m ≤ 2^h) (ht : t ≤ m) (d : Data k m) :
    play (rising k m h t ht) (pack d) = pack (patches t ht d) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : k+m ≤ 2^h := by unfold size rest at hh; omega
    rw [rising,play_append,ih,patchWord,play_four,Block.tree_eval _ _ _ he,
        patchBlock_eq,patches]

theorem lower_ok (hh : size k m ≤ 2^h) (hi : i+1 ≤ core k m)
    (x : ClockCycle.State (size k m)) :
    play (lowerWord k m h i hi) x = flip (win k m i hi).mid x := by
  have he : (win k m i hi).t ≤ 2^h := by
    change i ≤ 2^h
    unfold size rest at hh
    unfold core at hi
    omega
  rw [lowerWord,play_three,Block.tree_eval _ _ _ he,Window.block_eq]

theorem falling_ok (hh : size k m ≤ 2^h) (ht : t ≤ core k m)
    (x : ClockCycle.State (size k m)) :
    play (falling k m h t ht ++ [.lowNOT]) x =
      descend (t+1) (show t+1 ≤ size k m by unfold size rest core at *; omega) x := by
  induction t generalizing x with
  | zero =>
    change (fun j => if j = 0 then !x 0 else x j) = flip 0 x
    exact funext (fun j => (zero_NOT x j).symm)
  | succ t ih =>
    rw [falling,List.append_assoc,play_append,lower_ok hh,ih,descend]
    rfl

theorem word_ok (hh : size k m ≤ 2^h) (x : ClockCycle.State (size k m)) :
    play (word k m h) x = complete k m x := by
  have e := rising_ok hh (Nat.le_refl m) (unpack (k:=k) (m:=m) x)
  rw [pack_unpack] at e
  rw [word,play_append,e,falling_ok hh]
  rfl

theorem word_budget (hh : 2^h ≤ 2 * size k m) :
    (word k m h).length ≤ carryBudget k m := by
  have hw : width h ≤ perGate k m := Guard.square_le _ _ hh
  have hp : 0 < width h := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [word_length,carryBudget]
  change (m+core k m)*width h + 1 ≤ (m+(core k m+1))*perGate k m
  rw [← Nat.add_assoc m (core k m) 1,Nat.succ_mul (m+core k m)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.le_trans hp hw)

/-- Directly yields GoodCarry p r (word (64+r) (3^p-1) h) by unfolding
    that predicate. All roots use the *same* address field of 2*h bits. -/
theorem regular (k m : Nat) :
    ∃ h, size k m ≤ 2^h ∧ 2^h ≤ 2 * size k m ∧
      ((word k m h).length ≤ carryBudget k m ∧
       ∀ x, play (word k m h) x = complete k m x) := by
  obtain ⟨h,hl,hu⟩ := Guard.cover (rest k m)
  exact ⟨h,hl,hu,word_budget hu,word_ok hl⟩

/- Pointwise extraction, with no predecessor search over a list of roots. -/

theorem prior {v i j w : Nat} (hv : v < w) (hi : i < j) : i*w+v < j*w := by
  have he := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul] at he
  omega

theorem offset {i j w v : Nat} :
    (i+j)*w+v = i*w+(j*w+v) := by rw [Nat.add_mul,Nat.add_assoc]

theorem rising_read (ht : t ≤ m) (a : Fin m) (ha : a.val < t)
    {u : Nat} (hu : u < width h) :
    (rising k m h t ht)[a.val * width h + u]? = (patchWord k h a)[u]? := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [rising]
    by_cases e : a.val < t
    · rw [List.getElem?_append_left (by rw [rising_length]; exact prior hu e)]
      exact ih _ e
    · have he : a.val = t := by omega
      have hf : a = ⟨t,ht⟩ := Fin.ext he
      rw [he,List.getElem?_append_right (by rw [rising_length]; omega),
          rising_length,Nat.add_sub_cancel_left,hf]

theorem falling_read (ht : t ≤ core k m) (hi : i+1 ≤ core k m) (he : j+i+1 = t)
    {u : Nat} (hu : u < width h) :
    (falling k m h t ht)[j * width h + u]? = (lowerWord k m h i hi)[u]? := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    rw [falling]
    cases j with
    | zero =>
      have : i = t := by omega
      subst i
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by rw [lower_length]; exact hu)]
    | succ j =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [lower_length]; omega),
          lower_length,show j*width h + width h + u - width h = j*width h+u by omega]
      exact ih (j:=j) _ (by omega)

theorem ordinal_lt (path : Decoder.Path) : Decoder.ordinal path < width path.length := by
  have e := Decoder.tree_address patchFrame path 0
  by_cases h : (Guard.tree patchFrame path.length 0).length ≤ Decoder.ordinal path
  · rw [List.getElem?_eq_none h] at e
    contradiction
  rw [Guard.tree_length] at h
  exact Nat.lt_of_not_ge h

theorem word_four (k : Nat) (a : Fin m) (path : Decoder.Path) :
    (word k m path.length)[a.val * width path.length + Decoder.ordinal path]? =
      some (Leaf.four a (Decoder.predicate path, Decoder.label patchFrame path)) := by
  have hv := ordinal_lt path
  rw [word,List.getElem?_append_left (by rw [rising_length]; exact prior hv a.isLt),
      rising_read _ a a.isLt hv,patchWord,List.getElem?_map,Decoder.tree_address,
      Nat.zero_add]
  rfl

theorem word_three (hi : i+1 ≤ core k m) (he : j+i+1 = core k m) (path : Decoder.Path) :
    (word k m path.length)[(m+j)*width path.length + Decoder.ordinal path]? =
      some (Leaf.three (win k m i hi)
        (Decoder.predicate path, Decoder.label carryFrame path)) := by
  have hv := ordinal_lt path
  have hj : j < core k m := by omega
  rw [word,offset,List.getElem?_append_right (by rw [rising_length]; omega),
      rising_length,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [falling_length];exact prior hv hj),
      falling_read _ hi he hv,lowerWord,List.getElem?_map,Decoder.tree_address,
      Nat.zero_add]
  rfl

theorem word_last (k m h : Nat) :
    (word k m h)[(m+core k m)*width h]? = some Leaf.lowNOT := by
  rw [word,Nat.add_mul m (core k m),
      List.getElem?_append_right (by rw [rising_length]; omega),
      rising_length,Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [falling_length]; omega),falling_length,Nat.sub_self]
  rfl

#print axioms word_four
#print axioms word_three
#print axioms word_last

/- A job-indexed padding rule for BeforeAfter.cutBlocks. No access to
   the occurrence number is required. The final destination in each row
   is rot c 0, and the preceding destinations are rotations of successors. -/
section CutRows
open ReturnFocus.BeforeAfter
variable {X Y : Type} {U J : Nat}

theorem uniform_count (g : X → List Y) (hg : ∀ a, (g a).length = U) (l : List X) :
    (l.flatMap g).length = l.length * U := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,hg,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem uniform_hit (g : X → List Y) (hg : ∀ a, (g a).length = U) (l : List X)
    {a : X} (ha : l[i]? = some a) (hj : j < U) :
    (l.flatMap g)[i*U+j]? = (g a)[j]? := by
  induction l generalizing i with
  | nil => simp at ha
  | cons b l ih =>
    cases i with
    | zero =>
      have e : b = a := Option.some.inj ha
      subst b
      rw [Nat.zero_mul,Nat.zero_add,List.flatMap_cons,
          List.getElem?_append_left (by rw [hg]; exact hj)]
    | succ i =>
      rw [List.flatMap_cons,Nat.succ_mul,List.getElem?_append_right (by rw [hg]; omega),
          hg,show i*U+U+j-U=i*U+j by omega]
      exact ih ha

def align (idle : Y) (extra : Nat) (g : Mode m × Shear m → List Y)
    (a : Mode m × Shear m) :=
  g a ++ match a.1 with
  | .opened => []
  | .first c => if a.2.dst = rot c 0 then List.replicate extra idle else []

theorem no_extra (idle : Y) (extra : Nat) (g : Mode m × Shear m → List Y)
    (c : Site m) (l : Word m) (hl : ∀ a ∈ l, a.dst ≠ rot c 0) :
    (guarded (.first c) l).flatMap (align idle extra g) = (guarded (.first c) l).flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : align idle extra g (.first c,a) = g (.first c,a) := by
      simp [align,hl a List.mem_cons_self]
    change align idle extra g (.first c,a) ++ (guarded (.first c) l).flatMap _ =
      g (.first c,a) ++ (guarded (.first c) l).flatMap g
    rw [e,ih (fun b hb => hl _ (List.mem_cons_of_mem _ hb))]

theorem align_one (idle : Y) (extra : Nat) (g : Mode (m+1) × Shear (m+1) → List Y)
    (c : Site (m+1)) :
    (guarded (.first c) (rewind c)).flatMap (align idle extra g) =
      (guarded (.first c) (rewind c)).flatMap g ++ List.replicate extra idle := by
  have h := no_extra idle extra g c ((up (back m)).map (Shear.map (rot c) (rot_inj c)))
    (by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
      exact (rot_inj c).ne (Fin.succ_ne_zero b.dst))
  unfold guarded at h
  simp only [guarded,rewind,back,List.map_append,List.flatMap_append]
  rw [h]
  simp [align,Shear.map,headEdge,List.append_assoc]

/-- After padding, every cut candidate occupies exactly J*U symbols.
    In particular J and U may be powers of two although m+1 is not. -/
theorem pitch (idle : Y) (g : Mode (m+1) × Shear (m+1) → List Y)
    (hg : ∀ a, (g a).length = U) (hJ : m+1 ≤ J) (c : Site (m+1)) :
    ((guarded (.first c) (rewind c)).flatMap
       (align idle ((J-(m+1))*U) g)).length = J*U := by
  rw [align_one,List.length_append,uniform_count _ hg,guarded,List.length_map,
      rewind_length,List.length_replicate,← Nat.add_mul,Nat.add_sub_of_le hJ]

#print axioms uniform_hit
#print axioms align_one
#print axioms pitch
end CutRows

/- Entire layout, on the actual lists of jobs and carry leaves. Only
   the physical encoders and their width bounds are parameters. The
   returned Option is precisely the unpadded lookup used by make. -/
section Layout
open ReturnFocus.BeforeAfter
variable {Y : Type} {U V J : Nat}

def pad (idle : Y) (u : Nat) (l : List Y) := l ++ List.replicate (u-l.length) idle

theorem pad_length (idle : Y) {l : List Y} (hu : l.length ≤ U) :
    (pad idle U l).length = U := by
  rw [pad,List.length_append,List.length_replicate,Nat.add_sub_of_le hu]

theorem pad_read (idle : Y) (l : List Y) (hi : i < U) :
    (pad idle U l)[i]? = some (l[i]?.getD idle) := by
  by_cases e : i < l.length
  · rw [pad,List.getElem?_append_left e,List.getElem?_eq_getElem e]
    rfl
  · have hh : i-l.length < U-l.length := by omega
    rw [pad,List.getElem?_append_right (by omega),List.getElem?_eq_none (show l.length ≤ i by omega),
        List.getElem?_eq_getElem (by simpa using hh)]
    simp

/-- A physical encoder on each uniform block has one quotient and
    one remainder as address fields. -/
def slot {X : Type} (U : Nat) (l : List X) (g : X → List Y) (a : Nat) :=
  (l[a/U]?).bind (fun z => (g z)[a%U]?)

theorem slot_read {X : Type} (g : X → List Y) (hg : ∀ a, (g a).length = U)
    (hu : 0 < U) (l : List X) (a : Nat) :
    (l.flatMap g)[a]? = slot U l g a := by
  unfold slot
  cases hx : l[a/U]? with
  | none =>
    have he : l.length ≤ a/U := List.getElem?_eq_none_iff.mp hx
    exact List.getElem?_eq_none (by
      rw [uniform_count _ hg]
      exact (Nat.le_div_iff_mul_le hu).mp he)
  | some x =>
    have he := uniform_hit g hg l hx (Nat.mod_lt a hu)
    rw [Nat.mul_comm (a/U),Nat.div_add_mod] at he
    exact he

abbrev Job (m : Nat) := Mode m × Shear m

def line (c : Site m) := guarded (.first c) (rewind c)

def row (idle : Y) (J U : Nat) (g : Job m → List Y) (c : Site m) :=
  (line c).flatMap (align idle ((J-m)*U) g)

theorem row_length (idle : Y) (g : Job m → List Y) (hm : 0 < m) (hJ : m ≤ J)
    (hg : ∀ a, (g a).length = U) (c : Site m) :
    (row idle J U g c).length = J*U := by
  cases m with
  | zero => omega
  | succ m => exact pitch idle g hg hJ c

theorem row_read (idle : Y) (g : Job m → List Y) (hm : 0 < m) (hJ : m ≤ J)
    (hg : ∀ a, (g a).length = U) (hu : 0 < U) (c : Site m) (a : Nat) (ha : a < J*U) :
    (row idle J U g c)[a]? =
      if a < m*U then slot U (line c) g a else some idle := by
  have eq : row idle J U g c = (line c).flatMap g ++ List.replicate ((J-m)*U) idle := by
    cases m with
    | zero => omega
    | succ m => exact align_one idle _ g c
  have hl : ((line c).flatMap g).length = m*U := by
    rw [uniform_count _ hg,line,guarded,List.length_map,rewind_length]
  rw [eq]
  split
  next h => rw [List.getElem?_append_left (by omega),slot_read g hg hu]
  next h =>
    have hbound : a-m*U < (J-m)*U := by
      rw [Nat.sub_mul]
      omega
    rw [List.getElem?_append_right (by omega),hl,
      List.getElem?_eq_getElem (by simpa using hbound)]
    simp

def front (m : Nat) := guarded .opened (fan m false)

def expanded (ring idle : Y) (h J U : Nat) (g : Job m → List Y) (v : Leaf k m → List Y) :=
  let u := align idle ((J-m)*U) g
  ring :: ((afterCode m).flatMap u ++
    ((word k m h).flatMap v ++ (beforeCode m).flatMap u))

theorem opened_plain (idle : Y) (extra : Nat) (g : Job m → List Y) (l : Word m) :
    (guarded .opened l).flatMap (align idle extra g) = (guarded .opened l).flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : align idle extra g (.opened,a) = g (.opened,a) := by simp [align]
    change align idle extra g (.opened,a) ++ (guarded .opened l).flatMap _ =
      g (.opened,a) ++ (guarded .opened l).flatMap g
    rw [e,ih]

theorem expanded_parts (ring idle : Y) (h J U : Nat) (g : Job m → List Y)
    (v : Leaf k m → List Y) :
    expanded ring idle h J U g v =
      ring :: ((front m).flatMap g ++
        ((List.finRange (m+1)).flatMap (row idle J U g) ++
          ((word k m h).flatMap v ++ (beforeCode m).flatMap g))) := by
  have he (l : List (Site m)) :
      (cutBlocks l).flatMap (align idle ((J-m)*U) g) = l.flatMap (row idle J U g) := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      change (line c ++ cutBlocks l).flatMap _ = _
      rw [List.flatMap_append,ih,List.flatMap_cons]
      rfl
  simp only [expanded,afterCode,List.flatMap_append,opened_plain,he,beforeCode,
    front,List.append_assoc]

theorem expanded_length (ring idle : Y) (h : Nat) (g : Job m → List Y)
    (v : Leaf k m → List Y) (hm : 0 < m) (hJ : m ≤ J)
    (hg : ∀ a, (g a).length = U) (hv : ∀ a, (v a).length = V) :
    (expanded ring idle h J U g v).length =
      1 + m*U + (m+1)*(J*U) + ((m+core k m)*width h + 1)*V + m*U := by
  rw [expanded_parts,List.length_cons,List.length_append,List.length_append,List.length_append,
      uniform_count _ hg,uniform_count _ (row_length idle g hm hJ hg),uniform_count _ hv,
      uniform_count _ hg,List.length_finRange,front,guarded,List.length_map,fan_length,
      word_length,(lengths _).1]
  omega

#print axioms pad_read
#print axioms slot_read
#print axioms row_read
#print axioms expanded_parts
#print axioms expanded_length

private theorem sum_read (l w : List Y) (i : Nat) :
    (l++w)[i]? = if i < l.length then l[i]? else w[i-l.length]? := by
  split
  next h => exact List.getElem?_append_left h
  next h => exact List.getElem?_append_right (by omega)

def locate (ring idle : Y) (h J U V : Nat) (g : Job m → List Y)
    (v : Leaf k m → List Y) : Nat → Option Y
  | 0 => some ring
  | i+1 =>
    let j := i-m*U
    let q := j-(m+1)*(J*U)
    let T := ((m+core k m)*width h+1)*V
    if i < m*U then slot U (front m) g i
    else if j < (m+1)*(J*U) then
      slot (J*U) (List.finRange (m+1)) (row idle J U g) j
    else if q < T then slot V (word k m h) v q
    else slot U (beforeCode m) g (q-T)

/-- Physical address zero is reserved. Only additions/subtractions of
    fixed boundaries, comparisons, and U, J*U, V slot fields remain.
    This identity includes out-of-range addresses, which return none. -/
theorem expanded_at (ring idle : Y) (h : Nat) (g : Job m → List Y)
    (v : Leaf k m → List Y) (hm : 0 < m) (hJ : m ≤ J)
    (hg : ∀ a, (g a).length = U) (hv : ∀ a, (v a).length = V)
    (hu : 0 < U) (hw : 0 < V) (a : Nat) :
    (expanded ring idle h J U g v)[a]? = locate ring idle h J U V g v a := by
  rw [expanded_parts]
  cases a with
  | zero => rfl
  | succ a =>
    have he := row_length idle g hm hJ hg
    have hp : 0 < J*U := Nat.mul_pos (by omega) hu
    have hf : (front m).length = m := by rw [front,guarded,List.length_map,fan_length]
    simp only [locate,List.getElem?_cons_succ,sum_read,uniform_count _ hg,
      uniform_count _ hv,uniform_count _ he,List.length_finRange,word_length,
      hf,slot_read _ hg hu,slot_read _ hv hw,slot_read _ he hp]

#print axioms expanded_at
end Layout

#print axioms regular
#print axioms word_length
#print axioms word_ok
#print axioms word_budget
end ReturnFocus.SeedIndex
