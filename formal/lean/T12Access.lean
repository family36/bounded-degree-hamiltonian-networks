import T12Tree

/- Port exchanges at the last stage. The mixed word has the same physical
   coordinate system as the original terminal instructions. -/
namespace ReturnFocus.T12Access
open ClockCycle Locality Bridge
open Route (n sz Bits Pos read exchange ex_other central rename)
open T12Tree (edge parent path pull)
variable {p r h : Nat}

abbrev Letter (p r : Nat) := Op ⊕ Site p 0 r

noncomputable def act (p r : Nat) (t : Taps p 0) : Assembler.Act (Letter p r) (n p r)
  | β, .inl a => (machine (sz p r) t id).act β a
  | _, .inr a => edge (sz p r) a

noncomputable def onBits (t : Taps p 0) (β : Dye) : Letter p r → Bits p r → Bits p r
  | .inl a, x => Route.step t β a x
  | .inr a, x => x ∘ exchange a (parent a)

noncomputable def play (t : Taps p 0) (β : Dye) : List (Letter p r) → Bits p r → Bits p r
  | [], x => x
  | g :: w, x => play t β w (onBits t β g x)

theorem play_append (t : Taps p 0) (β : Dye) (u w : List (Letter p r)) (x : Bits p r) :
    play t β (u ++ w) x = play t β w (play t β u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih => exact ih (onBits t β g x)

theorem read_act (p r : Nat) (t : Taps p 0) (β : Dye) (g : Letter p r) (x : State (n p r)) :
    read p r (act p r t β g x) = onBits t β g (read p r x) := by
  cases g with
  | inl a => exact Route.read_step p r t β a x
  | inr a =>
    funext i
    exact T12Tree.edge_wire (sz p r) a x i

theorem read_run (p r : Nat) (t : Taps p 0) (β : Dye) (w : List (Letter p r)) (x : State (n p r)) :
    read p r (Assembler.run (act p r t) β w x) = play t β w (read p r x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    change read p r (Assembler.run (act p r t) β w (act p r t β g x)) = _
    rw [ih,read_act,play]

theorem center_eq (t : Taps p 0) (β : Dye) (g : Borrow.Gate Port) (x : Bits p r) :
    play t β [.inl (central g)] x = (rename Site.y g).act x := Route.step_central t β g x

theorem play_tree (t : Taps p 0) (β : Dye) (w : List (Pos p r)) (x : Bits p r) :
    play t β (w.map Sum.inr) x = x ∘ pull w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,play,ih]
    rfl

def visit (z : Port) (u : Pin) (w : List (Pos p r)) : List (Letter p r) :=
  w.map Sum.inr ++ [.inl (.swap (.y z) u)] ++ w.reverse.map Sum.inr

theorem visit_eq (t : Taps p 0) (β : Dye) (z : Port) (u : Pin) (w : List (Pos p r))
    (j : Pos p r) (hj : terminal p 0 r u = some j) (x : Bits p r) :
    play t β (visit z u w) x = x ∘ exchange (.y z) (pull w j) := by
  rw [visit,play_append,play_append,play_tree,play,play,onBits,
    Route.step_swap _ _ _ _ (.y z) j rfl hj,play_tree]
  funext i
  simp only [Function.comp_apply,Route.ex_conj _ _ (T12Tree.pull_reverse w)
    (T12Tree.reverse_pull w),T12Tree.pull_y]

def access (z : Port) : Pos p r → List (Letter p r)
  | .y u => if z = u then [] else [.inl (.swap (.y z) (.y u))]
  | .cell i high => visit z (if high then .hi else .lo) (path (fun q => .cell q high) i)
  | .tape i => visit z .head (path Site.tape i)

theorem access_eq (t : Taps p 0) (β : Dye) (z : Port) (i : Pos p r) (x : Bits p r) :
    play t β (access z i) x = x ∘ exchange (.y z) i := by
  cases i with
  | y u =>
    rw [access]
    split
    next h =>
      subst u
      funext j
      by_cases he : (.y z : Pos p r) = j
      · subst j
        simp [play]
      · simp only [play,Function.comp_apply,ex_other he he]
    next => exact Route.step_swap t β (.y z) (.y u) _ _ rfl rfl x
  | cell j high =>
    have hp : 0 < 3^p := Nat.pow_pos (by decide)
    have e : residue p 0 = ⟨0,hp⟩ := Fin.ext (Nat.zero_mod _)
    have hj : terminal p 0 r (if high then .hi else .lo) = some (.cell ⟨0,hp⟩ high) := by
      rw [← e]
      cases high <;> rfl
    rw [access,visit_eq _ _ _ _ _ _ hj,
      T12Tree.pull_path (fun q => Site.cell q high) (fun _ => rfl) j hp]
  | tape j =>
    have hr : 0 < 0+r := Nat.zero_lt_of_lt j.isLt
    have hj : terminal p 0 r .head = some (.tape ⟨0,hr⟩) := by
      simp only [terminal,hr,↓reduceDIte]
    rw [access,visit_eq _ _ _ _ _ _ hj,T12Tree.pull_path Site.tape (fun _ => rfl) j hr]

theorem visit_size (z : Port) (u : Pin) (w : List (Pos p r)) :
    (visit z u w).length = 2*w.length+1 := by
  simp only [visit,List.length_append,List.length_cons,List.length_nil,
    List.length_map,List.length_reverse]
  omega

theorem access_size (hp : 3^p ≤ 2^h) (hr : r ≤ 2^h) (z : Port) (i : Pos p r) :
    (access z i).length ≤ 2*h+1 := by
  cases i with
  | y u =>
    rw [access]
    split
    · exact Nat.zero_le _
    · exact Nat.le_add_left _ _
  | cell j high =>
    rw [access,visit_size]
    have hj := T12Tree.path_length (fun q => Site.cell (k := 0) (r := r) q high) j
      (Nat.lt_of_lt_of_le j.isLt hp)
    omega
  | tape j =>
    rw [access,visit_size]
    have hj : j.val < 2^h := by have := j.isLt; omega
    have hl := T12Tree.path_length (Site.tape (p := p) (k := 0) (r := r)) j hj
    omega

#check act
#check read_run
#check center_eq
#check access_eq
#check access_size
#print axioms play_append
#print axioms read_run
#print axioms center_eq
#print axioms access_eq
#print axioms access_size

end ReturnFocus.T12Access
