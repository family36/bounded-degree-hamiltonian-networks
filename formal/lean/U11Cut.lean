import U11CutJob

/-!
The two scans visit destinations n−1,…,0 and n,…,1. The list is fixed.
Only the proof filters it, using preservation of all marks.
-/
namespace ReturnFocus.U11Cut
open BeforeAfter
open ShearGate (passes passes_iff passes_same positive positive_same rev reverse_act)

variable {n : Nat}

/-- The net action of one pair. Both signs are accounted for, even for
arbitrary jobs whose two prefix lengths need not be ordered. -/
def choose (x : Vec n) (i : Job n) : Option (Shear n) :=
  if passes i.lo x then
    if passes i.hi x then none else some i.g
  else
    if passes i.hi x then some (rev i.g) else none

theorem play_select (l : List (Job n)) (x : Vec n) :
    play l x = run (l.filterMap (choose x)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have hs : choose (i.act x) = choose x := by
      funext j
      rw [choose, passes_same _ (i.same x), passes_same _ (i.same x), choose]
    rw [play, ih, hs, List.filterMap_cons, choose, Job.act, positive,
      passes_same _ (positive_same _ _ _), positive]
    cases passes i.lo x <;> cases passes i.hi x <;>
      first | rfl | exact congrArg (run (l.filterMap (choose x))) (reverse_act i.g x)

theorem passes_first (x : Vec n) (c : Site n) (hc : test (.first c) x = true)
    (t : Nat) : passes t x = true ↔ t ≤ c.val := by
  obtain ⟨bad, pre⟩ := (first_iff x c).mp hc
  rw [passes_iff]
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun hct => Bool.false_ne_true (bad.symm.trans (h c hct)))
  · exact fun ht i hi => pre i (Nat.lt_of_lt_of_le hi ht)

theorem all_cancel (x : Vec n) (h : test .opened x = true) (l : List (Job n)) :
    play l x = x := by
  have hp (t : Nat) : passes t x = true :=
    (passes_iff t x).mpr fun i _ => (uncut_iff x).mp h i
  have he : l.filterMap (choose x) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i _
    rw [choose, hp, hp]
    rfl
  rw [play_select, he, run]

def edge (i : Fin n) : Shear n :=
  ⟨i.castSucc, i.succ, fun h => Nat.ne_of_lt (Nat.lt_succ_self i.val) (congrArg Fin.val h), false⟩

theorem shifted_ne (i : Fin n) : i.succ ≠ next i.succ := by
  intro h
  by_cases he : i.succ = Fin.last n
  · rw [he, next_last] at h
    exact Fin.succ_ne_zero _ (he.trans h)
  · have hlt : i.val + 1 + 1 < n+1 := by
      have hne : i.val + 1 ≠ n := fun e => he (Fin.ext e)
      omega
    have e := congrArg Fin.val h
    change i.val + 1 = (i.val + 1 + 1) % (n+1) at e
    rw [Nat.mod_eq_of_lt hlt] at e
    omega

def front (i : Fin n) : Job n := ⟨i.val+1, n+1, edge i⟩
def rear (i : Fin n) : Job n := ⟨0, i.val+1, ⟨i.succ, next i.succ, shifted_ne i, false⟩⟩

def cuts (n : Nat) : List (Job n) :=
  (List.ofFn (@rear n) ++ List.ofFn (@front n)).reverse

theorem cuts_length (n : Nat) : (cuts n).length = n+n := by
  rw [cuts, List.length_reverse, List.length_append, List.length_ofFn, List.length_ofFn]

theorem back_order (n : Nat) : back n = (List.ofFn (@edge n)).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [back, ih, up, List.map_reverse, List.map_ofFn, List.ofFn_succ (f := @edge (n+1)),
      List.reverse_cons]
    rfl

theorem choose_front (x : Vec n) (c : Site n) (hc : test (.first c) x = true)
    (i : Fin n) : choose x (front i) = if i.val < c.val then some (front i).g else none := by
  have hn : ¬ n+1 ≤ c.val := Nat.not_le.mpr c.isLt
  simp only [choose, front, passes_first x c hc, hn, ite_false, Nat.succ_le_iff]

theorem choose_rear (x : Vec n) (c : Site n) (hc : test (.first c) x = true)
    (i : Fin n) : choose x (rear i) = if i.val < c.val then none else some (rear i).g := by
  simp only [choose, rear, passes_first x c hc, Nat.zero_le, ite_true, Nat.succ_le_iff]

private theorem split_at {α : Type} (f : Fin n → α) (a b : Nat) (h : a+b=n) :
    List.ofFn f = List.ofFn (fun i : Fin a => f ⟨i.val, by omega⟩) ++
      List.ofFn (fun i : Fin b => f ⟨a+i.val, by omega⟩) := by
  subst n
  exact List.ofFn_add

private theorem discard {α β : Type} {a : Nat} {f : Fin a → α} {g : α → Option β}
    (h : ∀ i, g (f i) = none) : (List.ofFn f).filterMap g = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro j hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  exact h i

private theorem retain {α β : Type} {a : Nat} {f : Fin a → α} {g : α → Option β}
    {w : Fin a → β} (h : ∀ i, g (f i) = some (w i)) :
    (List.ofFn f).filterMap g = List.ofFn w := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := w), List.filterMap_cons_some (h 0)]
    exact congrArg (List.cons (w 0)) (ih (fun i => h i.succ))

private theorem shear_ext (a b : Shear n) (hd : a.dst = b.dst)
    (hs : a.src = b.src) (hg : a.sign = b.sign) : a = b := by
  cases a
  cases b
  cases hd
  cases hs
  cases hg
  rfl

private theorem turn (c : Site n) (i : Fin n) (g : Shear n)
    (hd : g.dst = rot c i.castSucc) (hs : g.src = next g.dst) (hg : g.sign = false) :
    g = Shear.map (rot c) (rot_inj c) (edge i) := by
  apply shear_ext _ _ hd _ hg
  rw [hs, hd, ← rot_next, next_cast]
  rfl

/-- Exact list equality, including sources, destinations, order and signs.
We split the ascending lists before reversing. The rear survivors are
c+1,…,n, corresponding to the first n−c indices of the rotation.
The front survivors are 0,…,c−1, corresponding to its remaining c indices. -/
theorem cut_order (x : Vec n) (c : Site n) (hc : test (.first c) x = true) :
    (cuts n).filterMap (choose x) = rewind c := by
  rw [cuts, List.filterMap_reverse, rewind, back_order, List.map_reverse, List.map_ofFn]
  apply congrArg List.reverse
  rw [List.filterMap_append, split_at (@rear n) c.val (n-c.val) (by omega),
    split_at (@front n) c.val (n-c.val) (by omega),
    split_at (Shear.map (rot c) (rot_inj c) ∘ edge) (n-c.val) c.val (by omega),
    List.filterMap_append, List.filterMap_append]
  rw [discard (f := fun i : Fin c.val => rear (n:=n) ⟨i.val, by omega⟩)
        (g := choose x) (by intro i; rw [choose_rear x c hc, ite_eq_left i.isLt]),
      discard (f := fun i : Fin (n-c.val) => front (n:=n) ⟨c.val+i.val, by omega⟩)
        (g := choose x) (by intro i; rw [choose_front x c hc, ite_eq_right (by dsimp; omega)]),
      List.nil_append, List.append_nil]
  congr 1
  · apply retain
    intro i
    rw [choose_rear x c hc, ite_eq_right (by dsimp; omega), Function.comp_apply]
    apply congrArg some
    apply turn _ _ _ _ rfl rfl
    apply Fin.ext
    change c.val + i.val + 1 = (i.val + (c.val+1)) % (n+1)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · apply retain
    intro i
    rw [choose_front x c hc, ite_eq_left i.isLt, Function.comp_apply]
    apply congrArg some
    apply turn _ _ _ _ (next_cast (n:=n) ⟨i.val, by omega⟩).symm rfl
    apply Fin.ext
    change i.val = (n-c.val+i.val+(c.val+1)) % (n+1)
    rw [show n-c.val+i.val+(c.val+1) = i.val+(n+1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cut_ok (x : Vec n) (c : Site n) (hc : test (.first c) x = true) :
    play (cuts n) x = run (rewind c) x := by
  rw [play_select, cut_order x c hc]

theorem after_ok (ho : ∃ q : Nat, n = q+q) (x : Vec n) :
    canon (play (cuts n) (BeforeAfter.play (BeforeAfter.guarded .opened (fan n false)) x)) =
      Ring.after (canon x) := by
  rw [play_guarded, test]
  cases h : Ring.uncut (canon x) with
  | false =>
    obtain ⟨c, hc⟩ := first_exists x h
    change canon (play (cuts n) x) = _
    rw [cut_ok x c hc]
    exact rewind_after ho x c ((first_iff _ _).mp hc).1
  | true =>
    have ht : test .opened (run (fan n false) x) = true :=
      (test_same (run_mark _ x) .opened).trans h
    change canon (play (cuts n) (run (fan n false) x)) = _
    rw [all_cancel _ ht]
    exact canon_fan x h

#check play_select
#check passes_first
#check all_cancel
#check cuts
#check cuts_length
#check back_order
#check choose_front
#check choose_rear
#check cut_order
#check cut_ok
#check after_ok
#print axioms play_select
#print axioms passes_first
#print axioms all_cancel
#print axioms cuts
#print axioms cuts_length
#print axioms back_order
#print axioms choose_front
#print axioms choose_rear
#print axioms cut_order
#print axioms cut_ok
#print axioms after_ok
end ReturnFocus.U11Cut
