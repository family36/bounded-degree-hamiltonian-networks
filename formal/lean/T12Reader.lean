import T12Tree
import T12Port

/- The last stage chooses its word before receiving the colour, clock or data.
   To target any nonzero port z, one exchange precedes the two half words
   and one follows them. Both count towards the length in compile_signed.
   Port zero needs neither exchange. The reader uses no separate clock. -/
namespace ReturnFocus.T12Reader
open ClockCycle Locality PhysicalRing OpCodes Assembler Bridge Dispatch
open Formula (Triple)
variable {p k r b : Nat}

abbrev New (a p k r : Nat) :=
  Site p (Hierarchy.s a+k) r ⊕ (Bool × Guard.Frame Triple)

theorem tape_pos (a k r : Nat) : 0 < Hierarchy.s a+k+r := by
  have hp : 0 < Hierarchy.s a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  omega

def root (a : Nat) (sz : b = dim p k r) : Fin (Hierarchy.s a+b) :=
  wire (extend sz (Hierarchy.s a)) (.tape ⟨0,tape_pos a k r⟩)

noncomputable def act (a : Nat) (sz : b = dim p k r) (t : Taps p k) :
    Assembler.Act (Op ⊕ New a p k r) (Hierarchy.s a+b) := fun β g =>
  match g with
  | .inl u => StepAct a sz t β u
  | .inr (.inl u) => T12Tree.edge (extend sz (Hierarchy.s a)) u
  | .inr (.inr (c,v)) => condPort (extend sz (Hierarchy.s a)) (root a sz) c v

theorem old (a : Nat) (sz : b = dim p k r) (t : Taps p k) (β : Dye) (u : Op) :
    act a sz t β (.inl u) = (machine (extend sz (Hierarchy.s a)) (grow a t) id).act β u := rfl

theorem run_old (a : Nat) (sz : b = dim p k r) (t : Taps p k)
    (β : Dye) (w : List Op) (x : State (Hierarchy.s a+b)) :
    Assembler.run (act a sz t) β (w.map Sum.inl) x = Assembler.run (StepAct a sz t) β w x := by
  rw [Assembler.run,List.map_map]
  rfl

theorem support (a : Nat) (sz : b = dim p k r) (t : Taps p k) :
    ∀ j : Fin (Hierarchy.s a+b), ∃ l : List (Fin (Hierarchy.s a+b)), l.length ≤ 3 ∧
      ∀ β q, Wiring.Depends (fun x => act a sz t β (.inr q) x j) (j :: l) := by
  intro j
  let sz' := extend sz (Hierarchy.s a)
  by_cases hj : among sz' j
  · obtain ⟨l,n,h⟩ := cond_support sz' (root a sz) j hj
    refine ⟨l,n,?_⟩
    intro β q
    rcases q with u | ⟨c,v⟩
    · have he (x) : act a sz t β (.inr (.inl u)) x j = x j := by
        rcases hj with h0|h1|h2
        · rw [h0]; exact T12Tree.edge_y sz' u x 0
        · rw [h1]; exact T12Tree.edge_y sz' u x 1
        · rw [h2]; exact T12Tree.edge_y sz' u x 2
      intro x y hxy
      exact (he x).trans ((hxy j List.mem_cons_self).trans (he y).symm)
    · exact h c v
  · obtain ⟨l,n,h⟩ := T12Tree.support sz' j
    refine ⟨l,n,?_⟩
    intro β q
    rcases q with u | ⟨c,v⟩
    · exact h u
    · intro x y hxy
      have he (z) : act a sz t β (.inr (.inr (c,v))) z j = z j := by
        change condPort sz' (root a sz) c v z j = z j
        unfold condPort
        exact write_out sz' z _ j hj
      exact (he x).trans ((hxy j List.mem_cons_self).trans (he y).symm)

def treeWord (a : Nat) (w : List (Site p (Hierarchy.s a+k) r)) : List (Op ⊕ New a p k r) :=
  w.map fun u => .inr (.inl u)

theorem run_tree (a : Nat) (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (w : List (Site p (Hierarchy.s a+k) r)) (x : State (Hierarchy.s a+b)) :
    Assembler.run (act a sz t) β (treeWord a w) x =
      Assembler.run (fun _ => T12Tree.edge (extend sz (Hierarchy.s a))) β w x := by
  rw [treeWord,Assembler.run,List.map_map]
  rfl

theorem regs_tree (sz : b = dim p k r) (β : Dye) (w : List (Site p k r)) (x : State b) :
    regs sz (Assembler.run (fun _ => T12Tree.edge sz) β w x) = regs sz x := by
  have hy (z : Port) :
      Assembler.run (fun _ => T12Tree.edge sz) β w x (CellBit sz z) = x (CellBit sz z) :=
    T12Tree.run_y sz β w x z
  rw [regs,regs,hy,hy,hy]

/-- On non-port outputs the reverse path ignores every port input.
    The reverse identity alone would be insufficient after an update. -/
theorem restore_write (sz : b = dim p k r) (β : Dye) (w : List (Site p k r))
    (x : State b) (v : Triple) :
    Assembler.run (fun _ => T12Tree.edge sz) β w.reverse
      (write sz (Assembler.run (fun _ => T12Tree.edge sz) β w x) v) = write sz x v := by
  funext j
  let F := Assembler.run (fun _ => T12Tree.edge sz) β w
  by_cases hj : ∃ z : Port, j = CellBit sz z
  · obtain ⟨z,rfl⟩ := hj
    have h := T12Tree.run_y sz β w.reverse (write sz (F x) v) z
    apply h.trans
    have hf : F x (CellBit sz z) = x (CellBit sz z) := T12Tree.run_y sz β w x z
    change write sz (F x) v (CellBit sz z) = _
    simp only [write,hf]
  · have hout (u : Fin b) (hu : ∀ z : Port, u ≠ T12Tree.wire sz (.y z)) : ¬ among sz u :=
      fun h => h.elim (hu 0) (fun h' => h'.elim (hu 1) (hu 2))
    have hnj : ∀ z : Port, j ≠ T12Tree.wire sz (.y z) := fun z h => hj ⟨z,h⟩
    have h := T12Tree.run_other sz β w.reverse (write sz (F x) v) (F x)
      (fun u hu => write_out sz (F x) v u (hout u hu)) j hnj
    exact h.trans ((congrFun (T12Tree.run_reverse sz β w x) j).trans
      (write_out sz x v j (hout j hnj)).symm)

/-- Both endpoints of every edge stay inside the prefix. -/
def inClock (a : Nat) (u : Site p (Hierarchy.s a+k) r) : Prop :=
  ∃ j : Fin (Hierarchy.s a+k+r), u = .tape j ∧ j.val < Hierarchy.s a

theorem prefix_walk (a T : Nat) (hs : Hierarchy.s a ≤ 2^T) (sz : b = dim p k r)
    (i : Fin (Hierarchy.s a)) :
    ∃ w : List (Site p (Hierarchy.s a+k) r), w.length ≤ T ∧
      (∀ u ∈ w, inClock a u ∧ inClock a (T12Tree.parent u)) ∧
      ∀ (β : Dye) (x : State (Hierarchy.s a+b)),
        Assembler.run (fun _ => T12Tree.edge (extend sz (Hierarchy.s a))) β w x (root a sz) =
          clockPart (Hierarchy.s a) x i := by
  let d := (i.castAdd k).castAdd r
  let tag := @Site.tape p (Hierarchy.s a+k) r
  have hi : d.val < Hierarchy.s a := i.isLt
  refine ⟨T12Tree.path tag d,T12Tree.path_length tag d (Nat.lt_of_lt_of_le hi hs),?_,?_⟩
  · intro u hu
    obtain ⟨j,rfl,hj⟩ := T12Tree.path_mem tag d u hu
    have hc := Nat.lt_of_le_of_lt hj hi
    exact ⟨⟨j,rfl,hc⟩,⟨T12Tree.half j,rfl,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc⟩⟩
  · intro β x
    change Assembler.run _ β (T12Tree.path tag d) x
      (T12Tree.wire (extend sz (Hierarchy.s a)) (tag ⟨0,tape_pos a k r⟩)) = _
    rw [T12Tree.run_wire,T12Tree.pull_path tag (fun _ => rfl)]
    exact congrArg x (clock_wire sz i)

theorem compile_letter (a T : Nat) (hs : Hierarchy.s a ≤ 2^T) (sz : b = dim p k r)
    (t : Taps p k) (u : Nat) (v : Guard.Frame Triple) :
    ∃ w : List (Op ⊕ New a p k r), w.length ≤ 2*T+1 ∧
      ∀ (β : Dye) (x : State (Hierarchy.s a+b)),
        Assembler.run (act a sz t) β w x =
          write (extend sz (Hierarchy.s a)) x
            (if Formula.read u (clockPart (Hierarchy.s a) x) then
              Guard.act v (regs (extend sz (Hierarchy.s a)) x) else
              regs (extend sz (Hierarchy.s a)) x) := by
  let sz' := extend sz (Hierarchy.s a)
  by_cases hu : u < Hierarchy.s a
  · obtain ⟨w,hw,_,he⟩ := prefix_walk a T hs sz ⟨u,hu⟩
    refine ⟨treeWord a w ++ ([.inr (.inr (false,v))] ++ treeWord a w.reverse),?_,?_⟩
    · simp only [treeWord,List.length_append,List.length_reverse,List.length_map,
        List.length_cons,List.length_nil]
      omega
    · intro β x
      rw [Assembler.run_append,Assembler.run_append,run_tree,run_tree]
      change Assembler.run (fun _ => T12Tree.edge sz') β w.reverse
        (condPort sz' (root a sz) false v (Assembler.run (fun _ => T12Tree.edge sz') β w x)) = _
      unfold condPort
      rw [regs_tree,he]
      simp only [Formula.read,hu,↓reduceDIte,Bool.false_eq_true,ite_false]
      exact restore_write sz' β w x _
  · refine ⟨[.inr (.inr (true,v))],by simp,?_⟩
    intro β x
    rw [Formula.read,dite_eq_right hu]
    rfl

theorem compile_guard (a T : Nat) (hs : Hierarchy.s a ≤ 2^T) (sz : b = dim p k r)
    (t : Taps p k) (q : Guard.Word Triple) :
    ∃ w : List (Op ⊕ New a p k r), w.length ≤ q.length * (2*T+1) ∧
      ∀ (β : Dye) (x : State (Hierarchy.s a+b)),
        Assembler.run (act a sz t) β w x = write (extend sz (Hierarchy.s a)) x
          (Guard.run Formula.read (clockPart (Hierarchy.s a) x) q
            (regs (extend sz (Hierarchy.s a)) x)) := by
  induction q with
  | nil =>
    refine ⟨[],Nat.zero_le _,?_⟩
    intro β x
    exact (write_regs _ x).symm
  | cons u q ih =>
    obtain ⟨i,v⟩ := u
    obtain ⟨l,hl,vl⟩ := compile_letter a T hs sz t i v
    obtain ⟨w,hw,vw⟩ := ih
    refine ⟨l ++ w,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro β x
      rw [Assembler.run_append,vl,vw,clockPart_write sz,regs_write,write_write,Guard.run]

/-- The two half words run consecutively, for either requested polarity. -/
theorem compile_first (a H T : Nat) (hs : Hierarchy.s a ≤ 2^T)
    (e : Formula.Expr (Hierarchy.s a)) (h : U11Formula.Cert H e) (pol : Bool)
    (sz : b = dim p k r) (t : Taps p k) :
    ∃ w : List (Op ⊕ New a p k r), w.length ≤ 8 * 4^H * (2*T+1) ∧
      ∀ (β : Dye) (i : Fin (2^Hierarchy.s a)) (y : State b),
        Assembler.run (act a sz t) β w (pack (i,y)) =
          pack (i,if Formula.val (binary i) e = pol then toggle (CellBit sz 0) y else y) := by
  obtain ⟨l,hl,vl⟩ := h.words pol (Formula.half false)
  obtain ⟨r,hr,vr⟩ := h.words pol (Formula.half true)
  have hq (x : Formula.Bits (Hierarchy.s a)) (v : Triple) :
      Guard.run Formula.read x (l ++ r) v =
        if Formula.val x e = pol then (!v.1,v.2) else v := by
    obtain ⟨u,i,j⟩ := v
    rw [Guard.run_append,vl,vr]
    split
    · exact Formula.both u i j
    · rfl
  obtain ⟨w,hw,vw⟩ := compile_guard a T hs sz t (l ++ r)
  refine ⟨w,Nat.le_trans hw (Nat.mul_le_mul_right _ ?_),?_⟩
  · rw [List.length_append]
    omega
  · intro β i y
    rw [vw,clockPart_pack,hq]
    split
    · rw [write_flip,PortControl.pack_toggle sz]
    · rw [write_regs]

/-- Both swaps lie outside the entire pair of half words, including for z=1,2. -/
theorem compile_signed (a H T : Nat) (hs : Hierarchy.s a ≤ 2^T)
    (e : Formula.Expr (Hierarchy.s a)) (h : U11Formula.Cert H e) (pol : Bool) (z : Port)
    (sz : b = dim p k r) (t : Taps p k) :
    ∃ w : List (Op ⊕ New a p k r), w.length ≤ 2 + 8 * 4^H * (2*T+1) ∧
      ∀ (β : Dye) (i : Fin (2^Hierarchy.s a)) (y : State b),
        Assembler.run (act a sz t) β w (pack (i,y)) =
          pack (i,if Formula.val (binary i) e = pol then toggle (CellBit sz z) y else y) := by
  obtain ⟨w,hw,vw⟩ := compile_first a H T hs e h pol sz t
  by_cases hz : z = 0
  · subst z
    exact ⟨w,by omega,vw⟩
  · let u : List (Op ⊕ New a p k r) := [PortGate.swapOp z 0].map Sum.inl
    refine ⟨u ++ (w ++ u),?_,?_⟩
    · rw [List.length_append,List.length_append,show u.length = 1 from rfl]
      omega
    · intro β i y
      have swap (x : State b) : Assembler.run (act a sz t) β u (pack (i,x)) =
          pack (i,PortGate.exchange (CellBit sz z) (CellBit sz 0) x) := by
        unfold u
        rw [run_old]
        exact PortGate.pack_swap sz (grow a t) β z 0 hz i x
      rw [Assembler.run_append,swap,Assembler.run_append,vw,swap]
      split
      · rw [exchange_toggle _ _ (PortControl.bit_ne sz hz)]
      · rw [PortGate.exchange_twice]

theorem compile_expr_tight (a H T : Nat) (hs : Hierarchy.s a ≤ 2^T)
    (e : Formula.Expr (Hierarchy.s a)) (h : U11Formula.Cert H e) (z : Port)
    (sz : b = dim p k r) (t : Taps p k) :
    ∃ w : List (Op ⊕ New a p k r), w.length ≤ 2 + 8 * 4^H * (2*T+1) ∧
      ∀ (β : Dye) (i : Fin (2^Hierarchy.s a)) (y : State b),
        Assembler.run (act a sz t) β w (pack (i,y)) =
          pack (i,if Formula.val (binary i) e then toggle (CellBit sz z) y else y) :=
  compile_signed a H T hs e h true z sz t

#check New
#print axioms New
#check tape_pos
#print axioms tape_pos
#check root
#print axioms root
#check act
#print axioms act
#check old
#print axioms old
#check run_old
#print axioms run_old
#check support
#print axioms support
#check treeWord
#print axioms treeWord
#check run_tree
#print axioms run_tree
#check regs_tree
#print axioms regs_tree
#check restore_write
#print axioms restore_write
#check inClock
#print axioms inClock
#check prefix_walk
#print axioms prefix_walk
#check compile_letter
#print axioms compile_letter
#check compile_guard
#print axioms compile_guard
#check compile_first
#print axioms compile_first
#check compile_signed
#print axioms compile_signed
#check compile_expr_tight
#print axioms compile_expr_tight
end ReturnFocus.T12Reader
