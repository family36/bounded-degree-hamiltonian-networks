import T12Access

/-!
Routing through the three fixed ports of the tree alphabet.
The logical layout and the central instruction are those of Route.
Only the two visits around a subword use T12Access.
-/
namespace ReturnFocus.T12Gate
open ClockCycle Locality
open Bridge (Dye)
open Route (n π Pos Bits rename exchange ex_ne ex_left ex_right ex_twice ex_other central)
open T12Access (Letter act play play_append access access_eq access_size center_eq)

variable {p r h : Nat}

/-- The two visits have the same effect on positions, an involution. -/
def through (z : Port) (i : Pos p r) (u : List (Letter p r)) : List (Letter p r) :=
  access z i ++ u ++ access z i

theorem through_eq (t : Taps p 0) (β : Dye) (z : Port) (i : Pos p r)
    {u : List (Letter p r)} {g : Borrow.Gate (Pos p r)}
    (hu : ∀ x, play t β u x = g.act x) (x : Bits p r) :
    play t β (through z i u) x = (rename (exchange (.y z) i) g).act x := by
  rw [through,play_append,play_append,access_eq,hu,access_eq]
  exact Route.conjugate _ (ex_twice _ _) g x

theorem through_size (hp : 3^p ≤ 2^h) (hr : r ≤ 2^h)
    (z : Port) (i : Pos p r) (u : List (Letter p r)) :
    (through z i u).length ≤ u.length + 2 * (2*h+1) := by
  rw [through,List.length_append,List.length_append]
  have := access_size hp hr z i
  omega

/-- Use the target's current position first, and update both controls.
The second control also follows the move of the first one. -/
def routeGate : Borrow.Gate (Pos p r) → List (Letter p r)
  | .neg i => through 0 i [.inl (central (.neg 0))]
  | .cx a i =>
    let a' := exchange (.y 0) i a
    through 0 i (through 1 a' [.inl (central (.cx 1 0))])
  | .ccx a b i =>
    let a' := exchange (.y 0) i a
    let b' := exchange (.y 1) a' (exchange (.y 0) i b)
    through 0 i (through 1 a' (through 2 b' [.inl (central (.ccx 1 2 0))]))

/-- The equality holds on every wire, including ports that started out
holding other arguments of the gate. -/
theorem routeGate_eq (t : Taps p 0) (β : Dye) (g : Borrow.Gate (Pos p r))
    (hg : g.Valid) (x : Bits p r) :
    play t β (routeGate g) x = g.act x := by
  have h10 : (.y 1 : Pos p r) ≠ .y 0 := by simp
  have h20 : (.y 2 : Pos p r) ≠ .y 0 := by simp
  have h21 : (.y 2 : Pos p r) ≠ .y 1 := by simp
  cases g with
  | neg i =>
    have e := through_eq t β 0 i (center_eq t β (.neg 0)) x
    simpa only [routeGate,rename,ex_left] using e
  | cx a i =>
    have h : a ≠ i := hg
    let a' := exchange (.y 0) i a
    have ha : a' ≠ .y 0 := by
      simpa only [a',ex_right] using ex_ne (.y 0) i h
    have e := through_eq t β 0 i (through_eq t β 1 a' (center_eq t β (.cx 1 0))) x
    simp only [rename,ex_left,ex_other h10 ha] at e
    simpa only [routeGate,a',ex_twice] using e
  | ccx a b i =>
    change a ≠ b ∧ a ≠ i ∧ b ≠ i at hg
    obtain ⟨hab,hai,hbi⟩ := hg
    let a' := exchange (.y 0) i a
    let b₀ := exchange (.y 0) i b
    let b' := exchange (.y 1) a' b₀
    have ha : a' ≠ .y 0 := by
      simpa only [a',ex_right] using ex_ne (.y 0) i hai
    have hb : b₀ ≠ .y 0 := by
      simpa only [b₀,ex_right] using ex_ne (.y 0) i hbi
    have hba : b₀ ≠ a' := ex_ne (.y 0) i (Ne.symm hab)
    have hb1 : b' ≠ .y 1 := by
      simpa only [b',ex_right] using ex_ne (.y 1) a' hba
    have hb0 : b' ≠ .y 0 := by
      simpa only [b',ex_other h10 ha] using ex_ne (.y 1) a' hb
    have e := through_eq t β 0 i (through_eq t β 1 a' (through_eq t β 2 b'
      (center_eq t β (.ccx 1 2 0)))) x
    simp only [rename,ex_left,ex_other h21 hb1,ex_other h20 hb0,ex_other h10 ha] at e
    simpa only [routeGate,b',b₀,a',ex_twice] using e

theorem routeGate_size (hp : 3^p ≤ 2^h) (hr : r ≤ 2^h) (g : Borrow.Gate (Pos p r)) :
    (routeGate g).length ≤ 6 * (2*h+1) + 1 := by
  have cost (z : Port) (i : Pos p r) (w : List (Letter p r)) {k : Nat}
      (hw : w.length ≤ k) : (through z i w).length ≤ k + 2 * (2*h+1) :=
    Nat.le_trans (through_size hp hr z i w) (Nat.add_le_add_right hw _)
  have one (g : Borrow.Gate Port) :
      ([.inl (central g)] : List (Letter p r)).length ≤ 1 := Nat.le_refl _
  cases g with
  | neg i => exact Nat.le_trans (cost 0 i _ (one (.neg 0))) (by omega)
  | cx a i =>
    let a' := exchange (.y 0) i a
    exact Nat.le_trans (cost 0 i _ (cost 1 a' _ (one (.cx 1 0)))) (by omega)
  | ccx a b i =>
    let a' := exchange (.y 0) i a
    let b' := exchange (.y 1) a' (exchange (.y 0) i b)
    exact Nat.le_trans (cost 0 i _ (cost 1 a' _ (cost 2 b' _ (one (.ccx 1 2 0))))) (by omega)

def lower (p r : Nat) (g : Borrow.Gate (Fin (n p r))) : List (Letter p r) :=
  routeGate (rename (Route.site p r) g)

theorem lower_size (p r : Nat) (hp : 3^p ≤ 2^34) (hr : r ≤ 2^34)
    (g : Borrow.Gate (Fin (n p r))) :
    (lower p r g).length ≤ 415 :=
  routeGate_size hp hr (rename (Route.site p r) g)

theorem translation (p r : Nat) (t : Taps p 0) (β : Dye)
    (g : Borrow.Gate (Fin (n p r))) (hg : g.Valid) (x : State (n p r)) :
    Assembler.run (act p r t) β (lower p r g) (π p r x) = π p r (g.act x) := by
  apply Route.read_inj
  rw [T12Access.read_run,Route.read_π,Route.read_π,lower,
    routeGate_eq _ _ _ (Route.site_valid p r g hg),Route.site_act]

theorem word_translation (p r : Nat) (t : Taps p 0) (β : Dye)
    (w : Borrow.Word (Fin (n p r))) (hw : ∀ g ∈ w, g.Valid) (x : State (n p r)) :
    Assembler.run (act p r t) β (w.flatMap (lower p r)) (π p r x) =
      π p r (Borrow.run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    have hg := hw g (by simp)
    have h : ∀ a ∈ w, a.Valid := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    rw [List.flatMap_cons,Assembler.run_append,translation _ _ _ _ g hg,ih h,Borrow.run]

theorem word_size (p r : Nat) (hp : 3^p ≤ 2^34) (hr : r ≤ 2^34)
    (w : Borrow.Word (Fin (n p r))) :
    (w.flatMap (lower p r)).length ≤ w.length * 415 := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons g w ih =>
    have := lower_size p r hp hr g
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Compile once, before quantifying over taps, colours and input data. -/
theorem realizes (p r : Nat) (hp : 3^p ≤ 2^34) (hr : r ≤ 2^34)
    {X : Type} {code : X → State (n p r)} {f : X → X} {m : Nat}
    (h : CarryLeaf.Realizes code f m) :
    ∃ u : List (Letter p r), u.length ≤ m * 415 ∧
      ∀ (t : Taps p 0) (β : Dye) (d : X),
        Assembler.run (act p r t) β u (π p r (code d)) = π p r (code (f d)) := by
  obtain ⟨w,hw,hv,he⟩ := h
  refine ⟨w.flatMap (lower p r),Nat.le_trans (word_size p r hp hr w)
    (Nat.mul_le_mul_right _ hw),fun t β d => ?_⟩
  exact (word_translation p r t β w hv (code d)).trans (congrArg (π p r) (he d))

theorem leaf (p r : Nat) (hp : 3^p ≤ 2^34) (hr : r ≤ 2^34)
    (l : Carry.Leaf (64+r) (3^p-1)) :
    ∃ u : List (Letter p r), u.length ≤ 2496 * 415 ∧
      ∀ (t : Taps p 0) (β : Dye) (x : State (n p r)),
        Assembler.run (act p r t) β u (π p r x) = π p r (l.act x) := by
  have hn : 7 ≤ n p r := by unfold n Carry.size Carry.rest; omega
  exact realizes p r hp hr (CarryLeaf.place_leaf hn l)

theorem routed (p r : Nat) (hp : 3^p ≤ 2^34) (hr : r ≤ 2^34)
    {m : Nat} {f : Carry.Data (64+r) (3^p-1) → Carry.Data (64+r) (3^p-1)}
    (h : CarryLeaf.Realizes Carry.pack f m) :
    ∃ u : List (Letter p r), u.length ≤ m * 415 ∧
      ∀ (t : Taps p 0) (β : Dye) (d : Carry.Data (64+r) (3^p-1)),
        Assembler.run (act p r t) β u (π p r (Carry.pack d)) =
          π p r (Carry.pack (f d)) :=
  realizes p r hp hr h

#check T12Access.access_eq
#print axioms T12Access.access_eq
#check T12Access.access_size
#print axioms T12Access.access_size
#check T12Access.center_eq
#print axioms T12Access.center_eq
#check T12Access.read_run
#print axioms T12Access.read_run
#check Route.conjugate
#print axioms Route.conjugate
#check Route.site_valid
#print axioms Route.site_valid
#check Route.site_act
#print axioms Route.site_act
#check CarryLeaf.place_leaf
#print axioms CarryLeaf.place_leaf
#check through_eq
#print axioms through_eq
#check through_size
#print axioms through_size
#check routeGate_eq
#print axioms routeGate_eq
#check routeGate_size
#print axioms routeGate_size
#check lower_size
#print axioms lower_size
#check translation
#print axioms translation
#check word_translation
#print axioms word_translation
#check word_size
#print axioms word_size
#check realizes
#print axioms realizes
#check leaf
#print axioms leaf
#check routed
#print axioms routed

end ReturnFocus.T12Gate
