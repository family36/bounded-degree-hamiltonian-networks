import Std
import Guard

/- Gray path lowering of any endpoint transposition.
   The second part conditions the gate on an arbitrary predicate of two
   extra physical bits, not the entire distant environment. -/
namespace ReturnFocus.Leaf
open ReturnFocus.Guard

variable {α : Type} {n : Nat}
abbrev Bits (n : Nat) := Fin n → Bool
instance bitEq : DecidableEq (Bits n) := fun x y =>
  if h : ∀ i, x i = y i then .isTrue (funext h) else .isFalse (fun e => h (congrFun e))

def opposite (x : Bits n) (k : Fin n) := fun j => if j = k then !x j else x j
def exchange [DecidableEq α] (x y z : α) : α :=
  if z = x then y else if z = y then x else z

theorem opposite_ne (x : Bits n) (k : Fin n) : opposite x k ≠ x := by
  intro h
  have := congrFun h k
  simp [opposite] at this

theorem switch_twice [DecidableEq α] (x y z : α) :
    exchange x y (exchange x y z) = z := by
  by_cases h : z = x
  · subst z; by_cases hx : x = y <;> simp [exchange,hx,Ne.symm]
  by_cases h' : z = y
  · subst z; simp [exchange,h]
  simp [exchange,h,h']

theorem conjugate [DecidableEq α] (x z y u : α)
    (hxy : x ≠ y) (hzy : z ≠ y) :
    exchange x z (exchange z y (exchange x z u)) = exchange x y u := by
  by_cases hxz : x = z
  · subst z; by_cases hh : u = x <;> by_cases hh' : u = y <;>
      simp [exchange,hh,hh',Ne.symm hxy]
  by_cases h : u = x
  · subst u; simp [exchange,Ne.symm hxy,Ne.symm hzy]
  by_cases hz : u = z
  · subst u; simp [exchange,h,hxy,hzy,hxz]
  by_cases hy : u = y
  · subst u; simp [exchange,h,hz]
  simp [exchange,h,hz,hy]

structure Edge (n : Nat) where
  point : Bits n
  target : Fin n

def Edge.test (e : Edge n) (x : Bits n) : Bool :=
  decide (∀ i, i ≠ e.target → x i = e.point i)

def Edge.step (e : Edge n) (x : Bits n) :=
  if e.test x then opposite x e.target else x

theorem adj_ok (x : Bits n) (k : Fin n) (u : Bits n) :
    (Edge.mk x k).step u = exchange x (opposite x k) u := by
  unfold Edge.step Edge.test
  simp only [decide_eq_true_eq]
  split
  next h =>
    by_cases he : u k = x k
    · have hx : u = x := by
        funext j; by_cases hj : j = k
        · subst j; exact he
        exact h j hj
      rw [hx]; simp [exchange]
    · have hx : u = opposite x k := by
        funext j
        by_cases hj : j = k
        · subst j
          simp only [opposite,↓reduceIte]
          cases hh : u k <;> cases hq : x k <;> simp_all
        simp [opposite,hj,h j hj]
      rw [hx]
      simp only [exchange,opposite_ne,↓reduceIte]
      funext j
      by_cases hj : j = k <;> simp [opposite,hj]
  next h =>
    have h1 : u ≠ x := by intro he; subst u; exact h (by simp)
    have h2 : u ≠ opposite x k := by
      intro he; subst u
      exact h (by intro i hi; simp [opposite,hi])
    simp [exchange,h1,h2]

def play : List (Edge n) → Bits n → Bits n
  | [], z => z
  | e::w, z => play w (e.step z)

theorem play_append (a b : List (Edge n)) (z : Bits n) :
    play (a++b) z = play b (play a z) := by
  induction a generalizing z with
  | nil => rfl
  | cons e a ih => exact ih _

def walk (y : Bits n) : List (Fin n) → Bits n → List (Edge n)
  | [], _ => []
  | i::l, x =>
    if x i = y i then walk y l x else
    if opposite x i = y then [⟨x,i⟩]
    else ⟨x,i⟩ :: walk y l (opposite x i) ++ [⟨x,i⟩]

theorem walk_size (x y : Bits n) (l : List (Fin n)) :
    (walk y l x).length ≤ 2*l.length := by
  induction l generalizing x with
  | nil => simp [walk]
  | cons k l ih =>
    have hi := ih x
    have hj := ih (opposite x k)
    rw [walk]
    split
    · rw [List.length_cons]; omega
    · split
      · simp; omega
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega

theorem walk_ok (x y : Bits n) (l : List (Fin n))
    (covers : ∀ i, x i ≠ y i → i ∈ l) (u : Bits n) :
    play (walk y l x) u = exchange x y u := by
  induction l generalizing x u with
  | nil =>
    have he : x = y := by
      funext i
      apply Classical.byContradiction
      intro h
      exact List.not_mem_nil (covers i h)
    subst x
    rw [walk,play]; by_cases h : u = y <;> simp [exchange,h]
  | cons i l ih =>
    rw [walk]
    split
    next he =>
      apply ih
      intro j hj
      rcases List.mem_cons.mp (covers j hj) with rfl|h
      · exact (hj he).elim
      · exact h
    next hd =>
      split
      next hxy => simp only [play,adj_ok,hxy]
      next hzy =>
        have hxy : x ≠ y := fun e => hd (congrFun e _)
        have hsub : ∀ j, opposite x i j ≠ y j → j ∈ l := by
          intro j hj
          by_cases h : j = i
          · subst j
            simp only [opposite,↓reduceIte] at hj
            cases hx : x i <;> cases hy : y i <;> simp_all
          have hn : x j ≠ y j := by simpa [opposite,h] using hj
          exact (List.mem_cons.mp (covers j hn)).resolve_left h
        simp only [List.cons_append,play,play_append,adj_ok,ih _ hsub]
        exact conjugate x _ y u hxy hzy

def path (x y : Bits n) := walk y (List.finRange n) x
theorem path_ok (x y u : Bits n) : play (path x y) u = exchange x y u :=
  walk_ok _ _ _ (fun i _ => List.mem_finRange i) _
theorem path_size (x y : Bits n) : (path x y).length ≤ 2*n := by
  simpa [path] using walk_size x y (List.finRange n)


abbrev Pair := Bool × Bool
def pack (x : Bits n) (t : Pair) : Bits (n+2) :=
  Fin.addCases (motive := fun _ => Bool) x (fun i => if i.val = 0 then t.1 else t.2)

theorem pack_inj {x y : Bits n} {t u : Pair} :
    pack x t = pack y u ↔ x = y ∧ t = u := by
  constructor
  · intro h
    have hx : x = y := by
      funext j; simpa [pack] using congrFun h (j.castAdd 2)
    have h0 := congrFun h ((0 : Fin 2).natAdd n)
    have h1 := congrFun h ((1 : Fin 2).natAdd n)
    simp [pack] at h0 h1
    exact ⟨hx,Prod.ext h0 h1⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem packed_switch (x y z : Bits n) (t u : Pair) :
    exchange (pack x t) (pack y t) (pack z u) =
      pack (if u = t then exchange x y z else z) u := by
  by_cases h : u = t
  · subst u
    by_cases hx : z = x <;> by_cases hy : z = y <;> simp only [exchange,pack_inj,hx,hy, ↓reduceIte] <;> simp
    split <;> rfl
  simp [exchange,pack_inj,h]

def pairList : List Pair := [(false,false),(false,true),(true,false),(true,true)]

theorem unique_pairs : pairList.Nodup := by decide
theorem all_pairs (x : Pair) : x ∈ pairList := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

def byPair (x y : Bits n) (f : Pair → Bool) (l : List Pair) : List (Edge (n+2)) :=
  l.flatMap fun t => if f t then path (pack x t) (pack y t) else []

theorem byPair_size (x y : Bits n) (f : Pair → Bool) (l : List Pair) :
    (byPair x y f l).length ≤ l.length * (2*(n+2)) := by
  induction l with
  | nil => simp [byPair]
  | cons i l ih =>
    unfold byPair at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := path_size (pack x i) (pack y i)
    cases f i <;> simp only [↓reduceIte,Bool.false_eq_true,List.length_nil] <;> omega

theorem byPair_ok (x y z : Bits n) (t : Pair) (f : Pair → Bool) (l : List Pair)
    (hl : l.Nodup) :
    play (byPair x y f l) (pack z t) =
      pack (if t ∈ l ∧ f t then exchange x y z else z) t := by
  induction l generalizing z with
  | nil => simp [byPair,play]
  | cons u l ih =>
    have hno := (List.nodup_cons.mp hl).1
    specialize ih (hl := (List.nodup_cons.mp hl).2)
    unfold byPair at *
    rw [List.flatMap_cons,play_append]
    by_cases he : t = u
    · subst u
      cases h : f t <;> simp [play,path_ok,packed_switch,ih,h,hno]
    cases h : f u <;> simp [play,path_ok,packed_switch,ih,he]

def gated (enc : α → Bits n) (v : Frame α) (f : Pair → Bool) : List (Edge (n+2)) :=
  byPair (enc (v.pt .a)) (enc (v.pt .b)) f pairList ++
  byPair (enc (v.pt .c)) (enc (v.pt .d)) f pairList

theorem gated_size (enc : α → Bits n) (v : Frame α) (f : Pair → Bool) :
    (gated enc v f).length ≤ 16*(n+2) := by
  rw [gated,List.length_append]
  have h1 := byPair_size (enc (v.pt .a)) (enc (v.pt .b)) f pairList
  have h2 := byPair_size (enc (v.pt .c)) (enc (v.pt .d)) f pairList
  have hl : pairList.length = 4 := rfl
  rw [hl] at h1 h2
  omega

theorem label_eq (enc : α → Bits n) (hi : Function.Injective enc)
    (v : Frame α) (x : α) (i : P) :
    enc x = enc (v.pt i) ↔ v.tag x = some i :=
  ⟨fun h => by rw [hi h,v.decode],fun h => congrArg enc (v.encode x i h).symm⟩

theorem gated_ok (enc : α → Bits n) (hi : Function.Injective enc)
    (v : Frame α) (f : Pair → Bool) (x : α) (t : Pair) :
    play (gated enc v f) (pack (enc x) t) =
      pack (enc (if f t then act v x else x)) t := by
  rw [gated,play_append,byPair_ok _ _ _ _ _ _ unique_pairs,
    byPair_ok _ _ _ _ _ _ unique_pairs]
  have hm := all_pairs t
  cases he : f t
  · simp
  simp only [hm,and_self,↓reduceIte]
  cases h : v.tag x with
  | none => simp [exchange,label_eq enc hi,act,h]
  | some j =>
    rw [← v.encode x j h,act_on]
    cases j <;> simp [exchange,label_eq enc hi,v.decode,D]


abbrev Wire (n : Nat) := Option (Fin n)

def initial (x : Bits n) (d : Bool) : Wire n → Bool
  | none => d
  | some i => x i

def ctrls (e : Edge n) : List (Wire n) :=
  ((List.finRange n).erase e.target).map some

theorem member (e : Edge n) (i : Fin n) :
    some i ∈ ctrls e ↔ i ≠ e.target := by
  simp [ctrls,List.Nodup.mem_erase_iff (List.nodup_finRange n)]

theorem controls_nodup (e : Edge n) :
    ((some e.target : Wire n) :: none :: ctrls e).Nodup := by
  have hh : (ctrls e).Nodup :=
    (List.Nodup.erase e.target (List.nodup_finRange n)).map some (fun _ _ ne h => ne (Option.some.inj h))
  have hn : none ∉ ctrls e := by simp [ctrls]
  simp [hh,member,hn]

theorem controls_size (e : Edge n) : (ctrls e).length = n-1 := by
  rw [ctrls,List.length_map,List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]

theorem controls_test (e : Edge n) (x : Bits n) (d : Bool) :
    (ctrls e).all (fun j => initial x d j == initial e.point false j) = e.test x := by
  rw [Bool.eq_iff_iff,List.all_eq_true,Edge.test,decide_eq_true_eq]
  constructor
  · intro h i hi
    exact beq_iff_eq.mp (h (some i) ((member e i).mpr hi))
  · intro h i hi
    cases i with
    | none => simp [ctrls] at hi
    | some i => exact beq_iff_eq.mpr (h i ((member e i).mp hi))

theorem edge_local (e : Edge n) (x : Bits n) (d : Bool) (j : Wire n) :
    (if j = some e.target then initial x d j ^^
      (ctrls e).all (fun k => initial x d k == initial e.point false k)
     else initial x d j) = initial (e.step x) d j := by
  rw [controls_test]
  cases j with
  | none => rfl
  | some i =>
    by_cases h : i = e.target <;> cases he : e.test x <;>
      simp [Edge.step,opposite,initial,h,he]

#print axioms controls_nodup
#print axioms edge_local

#print axioms gated_ok
#print axioms gated_size

#print axioms path_ok
#print axioms path_size
end ReturnFocus.Leaf
