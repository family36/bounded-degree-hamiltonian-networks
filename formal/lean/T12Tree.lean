import Route

/- Three disjoint trees on the physical columns. The order of letters is
   chronological. The action on input coordinates is contravariant. -/
namespace ReturnFocus.T12Tree
open ClockCycle Locality Bridge
open Route (exchange ex_left ex_right ex_other ex_twice)
variable {p k r b T d : Nat}

def wire (sz : b = dim p k r) (i : Site p k r) : Fin b := (encode i).cast sz.symm

theorem wire_decode (sz : b = dim p k r) (j : Fin b) :
    wire sz (decode p k r (j.cast sz)) = j := by
  simp [wire,encode_decode]

def half (i : Fin d) : Fin d := ⟨i.val / 2, by omega⟩

def parent : Site p k r → Site p k r
  | .y z => .y z
  | .cell i high => .cell (half i) high
  | .tape i => .tape (half i)

/-- Missing children reuse the output's own input. -/
def down (i : Fin d) (side : Nat) : Fin d :=
  if h : 2*i.val + side < d then ⟨2*i.val + side,h⟩ else i

def child (side : Nat) : Site p k r → Site p k r
  | .y z => .y z
  | .cell i high => .cell (down i side) high
  | .tape i => .tape (down i side)

private theorem half_down (i : Fin d) : i = down (half i) 0 ∨ i = down (half i) 1 := by
  have hi := i.isLt
  by_cases h : i.val % 2 = 0
  · left
    have bound : 2 * (half i).val + 0 < d := by simp only [half]; omega
    simp only [down,bound,↓reduceDIte]
    apply Fin.ext
    simp only [half]
    omega
  · right
    have bound : 2 * (half i).val + 1 < d := by simp only [half]; omega
    simp only [down,bound,↓reduceDIte]
    apply Fin.ext
    simp only [half]
    omega

theorem parent_child (i : Site p k r) :
    i = child 0 (parent i) ∨ i = child 1 (parent i) := by
  cases i with
  | y _ => exact Or.inl rfl
  | cell j high =>
    exact (half_down j).imp (congrArg (fun q => Site.cell q high))
      (congrArg (fun q => Site.cell q high))
  | tape j => exact (half_down j).imp (congrArg Site.tape) (congrArg Site.tape)

def edge (sz : b = dim p k r) (a : Site p k r) (x : State b) : State b :=
  fun j => x (wire sz (exchange a (parent a) (decode p k r (j.cast sz))))

theorem edge_wire (sz : b = dim p k r) (a : Site p k r) (x : State b) (i : Site p k r) :
    edge sz a x (wire sz i) = x (wire sz (exchange a (parent a) i)) := by
  simp [edge,wire,decode_encode]

private theorem choices (i a : Site p k r) :
    exchange a (parent a) i ∈ [i,parent i,child 0 i,child 1 i] := by
  by_cases h : a = i
  · subst i
    simp
  by_cases e : parent a = i
  · subst i
    rw [ex_right]
    rcases parent_child a with h0 | h1
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h0)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton.mpr h1)))
  · rw [ex_other h e]
    exact List.mem_cons_self

theorem support (sz : b = dim p k r) (j : Fin b) :
    ∃ l : List (Fin b), l.length ≤ 3 ∧ ∀ a,
      Wiring.Depends (fun x => edge sz a x j) (j :: l) := by
  let i := decode p k r (j.cast sz)
  refine ⟨[parent i,child 0 i,child 1 i].map (wire sz),Nat.le_refl _,?_⟩
  intro a x y h
  apply h
  have m := List.mem_map_of_mem (f := wire sz) (choices i a)
  rw [List.map_cons, show wire sz i = j from wire_decode sz j] at m
  exact m

theorem exchange_y (a : Site p k r) (z : Port) :
    exchange a (parent a) (.y z) = .y z := by
  cases a with
  | y u =>
    by_cases e : u = z
    · subst z
      exact ex_left _ _
    · simp [parent,exchange,e]
  | cell _ _ | tape _ => simp [parent,exchange]

theorem edge_y (sz : b = dim p k r) (a : Site p k r) (x : State b) (z : Port) :
    edge sz a x (wire sz (.y z)) = x (wire sz (.y z)) := by
  rw [edge_wire,exchange_y]

/-- For a word of edge letters, this is the input site copied onto row i. -/
def pull : List (Site p k r) → Site p k r → Site p k r
  | [], i => i
  | a :: w, i => exchange a (parent a) (pull w i)

theorem pull_append (u w : List (Site p k r)) (i : Site p k r) :
    pull (u ++ w) i = pull u (pull w i) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,pull,ih,pull]

theorem pull_reverse (w : List (Site p k r)) (i : Site p k r) :
    pull w (pull w.reverse i) = i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,pull_append,pull,ih,pull,pull,ex_twice]

theorem reverse_pull (w : List (Site p k r)) (i : Site p k r) :
    pull w.reverse (pull w i) = i := by
  simpa only [List.reverse_reverse] using pull_reverse w.reverse i

theorem pull_y (w : List (Site p k r)) (z : Port) :
    pull w (.y z) = .y z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [pull,ih,exchange_y]

theorem run_wire (sz : b = dim p k r) (β : Dye) (w : List (Site p k r))
    (x : State b) (i : Site p k r) :
    Assembler.run (fun _ => edge sz) β w x (wire sz i) = x (wire sz (pull w i)) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change Assembler.run (fun _ => edge sz) β w (edge sz a x) (wire sz i) = _
    rw [ih,edge_wire,pull]

theorem run_y (sz : b = dim p k r) (β : Dye) (w : List (Site p k r))
    (x : State b) (z : Port) :
    Assembler.run (fun _ => edge sz) β w x (wire sz (.y z)) = x (wire sz (.y z)) := by
  rw [run_wire,pull_y]

theorem run_other (sz : b = dim p k r) (β : Dye) (w : List (Site p k r))
    (x y : State b) (h : ∀ j : Fin b, (∀ z : Port, j ≠ wire sz (.y z)) → x j = y j)
    (j : Fin b) (hj : ∀ z : Port, j ≠ wire sz (.y z)) :
    Assembler.run (fun _ => edge sz) β w x j = Assembler.run (fun _ => edge sz) β w y j := by
  let i := decode p k r (j.cast sz)
  have ej : wire sz i = j := wire_decode sz j
  rw [← ej,run_wire,run_wire]
  apply h
  intro z e
  have eq : pull w i = .y z := by
    simpa only [wire,Fin.cast_cast,Fin.cast_refl,id_eq,decode_encode] using
      congrArg (fun q => decode p k r (q.cast sz)) e
  have hi : i = .y z := by
    simpa only [reverse_pull,pull_y] using congrArg (pull w.reverse) eq
  exact hj z (ej.symm.trans (congrArg (wire sz) hi))

theorem run_reverse (sz : b = dim p k r) (β : Dye) (w : List (Site p k r))
    (x : State b) :
    Assembler.run (fun _ => edge sz) β w.reverse (Assembler.run (fun _ => edge sz) β w x) = x := by
  funext j
  rw [← wire_decode sz j,run_wire,run_wire,pull_reverse]

/-- The path is defined without choosing a depth bound. -/
def path (tag : Fin d → Site p k r) (i : Fin d) : List (Site p k r) :=
  if i.val = 0 then [] else tag i :: path tag (half i)
termination_by i.val
decreasing_by simp only [half]; omega

theorem path_length (tag : Fin d → Site p k r) (i : Fin d) (hi : i.val < 2^T) :
    (path tag i).length ≤ T := by
  induction T generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    rw [path,ite_eq_left (show i.val = 0 by omega)]
    exact Nat.le_refl _
  | succ T ih =>
    rw [path]
    split
    · exact Nat.zero_le _
    · rw [List.length_cons]
      apply Nat.succ_le_succ
      apply ih
      rw [Nat.pow_succ] at hi
      simp only [half]
      omega

theorem path_mem (tag : Fin d → Site p k r) (i : Fin d)
    (a : Site p k r) (ha : a ∈ path tag i) :
    ∃ j : Fin d, a = tag j ∧ j.val ≤ i.val := by
  rw [path] at ha
  split at ha
  · contradiction
  · rcases List.mem_cons.mp ha with h | h
    · exact ⟨i,h,Nat.le_refl _⟩
    · obtain ⟨j,e,hj⟩ := path_mem tag (half i) a h
      exact ⟨j,e,Nat.le_trans hj (Nat.div_le_self _ _)⟩
termination_by i.val
decreasing_by simp only [half]; omega

theorem pull_path (tag : Fin d → Site p k r) (ht : ∀ i, parent (tag i) = tag (half i))
    (i : Fin d) (hd : 0 < d) :
    pull (path tag i) (tag ⟨0,hd⟩) = tag i := by
  rw [path]
  split
  next h =>
    exact congrArg tag (Fin.ext h.symm)
  next =>
    rw [pull,pull_path tag ht (half i) hd,ht,ex_right]
termination_by i.val
decreasing_by simp only [half]; omega

theorem walk (sz : b = dim p k r) (i : Fin (k+r)) (hi : i.val < 2^T) (hp : 0 < k+r) :
    ∃ w : List (Site p k r), w.length ≤ T ∧ ∀ (β : Dye) (x : State b),
      Assembler.run (fun _ => edge sz) β w x (wire sz (.tape ⟨0,hp⟩)) = x (wire sz (.tape i)) := by
  refine ⟨path Site.tape i,path_length _ _ hi,?_⟩
  intro β x
  rw [run_wire,pull_path Site.tape (fun _ => rfl) i hp]

#check support
#check edge_y
#check run_y
#check run_other
#check run_reverse
#check path_mem
#check walk
#print axioms support
#print axioms edge_y
#print axioms run_y
#print axioms run_other
#print axioms run_reverse
#print axioms path_mem
#print axioms walk

end ReturnFocus.T12Tree
