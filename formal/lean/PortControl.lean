import Dispatch

/- A heavy involution already guarded by w can be controlled by a
   second bit z using a borrowed v. The old verifier never receives
   an extra opcode for doubly controlled bulk transformations. -/
namespace ReturnFocus.PortControl
open ClockCycle
open ReturnFocus Dispatch Locality PhysicalRing OpCodes Invariant Assembler Bridge
open scoped Classical
variable {a b s p k r K E D : Nat}

theorem bit_ne (sz : b = dim p k r) {z w : Port} (h : z ≠ w) :
    CellBit sz z ≠ CellBit sz w :=
  fun e => h (Site.y.inj (inject_wire sz e))

theorem choose_two (w : Port) :
    ∃ z v : Port, z ≠ w ∧ z ≠ v ∧ w ≠ v := by
  by_cases h0 : (0 : Port) = w
  · subst w; exact ⟨1,2,by decide,by decide,by decide⟩
  by_cases h1 : (1 : Port) = w
  · subst w; exact ⟨0,2,by decide,by decide,by decide⟩
  exact ⟨0,1,h0,by decide,Ne.symm h1⟩

theorem spare_cond {j l : Fin b} {H : State b → State b} (h : j ≠ l)
    (hj : Spare j H) (hl : Spare l H) : Spare j (controlled l H) := by
  refine ⟨?_,?_,?_⟩
  · intro y; cases hx : y l <;> simp [controlled,hx,hl.2.1,hj.1]
  · intro y; unfold controlled; split <;> simp [hj.2.1]
  · intro y
    have hh : toggle j y l = y l := ite_eq_right (Ne.symm h)
    cases hx : y l <;> simp [controlled,hx,hh,hj.2.2]

def conjunction (j l v : Fin b) (y : State b) : State b :=
  if y j && y l then toggle v y else y

theorem both (j l v : Fin b) (H : State b → State b)
    (hj : Spare j H) (hl : Spare l H) (hv : Spare v H)
    (hjv : j ≠ v) (hlv : l ≠ v) (y : State b) :
    controlled v H (conjunction j l v
      (controlled v H (conjunction j l v y))) =
      controlled j (controlled l H) y := by
  let f := (y j && y l) = true
  let Q := fun t => if f then toggle v t else t
  have hx (u : Fin b) (hu : u ≠ v) (h : Spare u H) :
      controlled v H (Q y) u = y u := by
    have hy : Q y u = y u := by unfold Q; split <;> simp [toggle,hu]
    unfold controlled
    split <;> simp [h.2.1,hy]
  have hc : conjunction j l v (controlled v H (Q y)) =
      Q (controlled v H (Q y)) := by
    rw [conjunction,hx j hjv hj,hx l hlv hl]
  change controlled v H (conjunction j l v (controlled v H (Q y))) = _
  rw [hc,dirty _ _ hv f y]
  unfold f
  cases h : y j <;> cases h' : y l <;> simp [controlled,h,h']

def andOp (j l v : Port) := Op.toffoli (.y j) (.y l) (.y v)

theorem andOrd {j l v : Port} (h : j ≠ l) (h' : j ≠ v) (h'' : l ≠ v) :
    Ordinary (andOp j l v) := by simp [Ordinary,andOp,legal,h,h',h'']

theorem andFire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (j l v : Port) (y : State b) :
    fire sz t β (andOp j l v) y =
      conjunction (CellBit sz j) (CellBit sz l) (CellBit sz v) y := by
  apply ext_wire sz
  intro u
  rw [PrefixMachine.one]
  by_cases hu : u = .y v
  · subst u
    simp [andOp,physicalRow,gate,terminal,Row.run,source,conjunction,CellBit]
    cases y (wire sz (.y j)) <;> cases y (wire sz (.y l)) <;> simp [toggle_at]
  · have h := (inject_wire sz).ne hu
    have hh : physicalRow t β u (andOp j l v) = idle := by
      simp [andOp,physicalRow,gate,terminal,Ne.symm hu]
    rw [hh]
    change y (wire sz u) = _
    unfold conjunction; split <;> simp [toggle,CellBit,h]

theorem pack_bit (sz : b = dim p k r) (z : Port) (i : Fin (2^s)) (y : State b) :
    pack (i,y) (CellBit (extend sz s) z) = y (CellBit sz z) := by
  change pack (i,y) (wire (extend sz s) (old s (.y z))) = _
  rw [old_wire]
  exact Fin.addCases_right _

theorem pack_toggle (sz : b = dim p k r) (z : Port) (i : Fin (2^s)) (y : State b) :
    toggle (CellBit (extend sz s) z) (pack (i,y)) =
      pack (i,toggle (CellBit sz z) y) := by
  have he : CellBit (extend sz s) z = (CellBit sz z).natAdd s := old_wire sz s (.y z)
  rw [he]
  funext u
  cases u using Fin.addCases with
  | left u =>
    have hn : u.castAdd b ≠ (CellBit sz z).natAdd s := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h'
      omega
    simp [toggle,hn,pack]
  | right u =>
    simp [toggle,pack,Fin.ext_iff]

theorem pack_and (sz : b = dim p k r) (t' : Taps p (s+k)) (β : Dye)
    (j l v : Port) (i : Fin (2^s)) (y : State b) :
    Assembler.run (fire (extend sz s) t') β [andOp j l v] (pack (i,y)) =
      pack (i,conjunction (CellBit sz j) (CellBit sz l) (CellBit sz v) y) := by
  change fire (extend sz s) t' β (andOp j l v) (pack (i,y)) = _
  rw [andFire,conjunction,conjunction,pack_bit sz,pack_bit sz]
  split
  · exact pack_toggle sz v i y
  · rfl

def Bare (a : Nat) (sz : b = dim p k r) (t : Taps p k) (u : Heavy) :=
  (∀ β z, Spare (CellBit sz z) (fire sz t β (.heavy none u))) ∧
  (∀ β z, fire sz t β (.heavy (some z) u) =
    controlled (CellBit sz z) (fire sz t β (.heavy none u))) ∧
  ∀ z, ∃ w : List Op, w.length ≤ 2^17 * (Hierarchy.s a)^3 ∧
    (∀ g ∈ w, Ordinary g) ∧ ∀ β (i : Fin (2^(Hierarchy.s a))) y,
      Assembler.run (StepAct a sz t) β w (pack (i,y)) =
        pack (i,fire sz t β (.heavy (some z) u) y)

def Pulse (E a : Nat) (sz : b = dim p k r) (t : Taps p k) (g : Op) :=
  ∃ (z : Port) (v : List Op), Small E a v ∧
    (∀ β, Spare (CellBit sz z) (fire sz t β g)) ∧
    ∀ β (i : Fin (2^(Hierarchy.s a))) y,
      Assembler.run (StepAct a sz t) β v (pack (i,y)) =
        pack (i,controlled (CellBit sz z) (fire sz t β g) y)

theorem from_bare (hE : 44 ≤ E) (sz : b = dim p k r) (t : Taps p k)
    (u : Heavy) (c : Option Port) (hu : Bare a sz t u) :
    Pulse E a sz t (.heavy c u) := by
  obtain ⟨hs,hc,hv⟩ := hu
  have bound : 2^17 * (Hierarchy.s a)^3 ≤ Hierarchy.budget 20 a :=
    pow_cost (c:=17) (d:=3) (by decide) _
  have large : 4 * Hierarchy.budget 20 a ≤ Hierarchy.budget E a :=
    scale (c:=2) (by omega) _
  cases c with
  | none =>
    obtain ⟨w,hw,ho,he⟩ := hv 0
    exact ⟨0,w,⟨by omega,ho⟩,fun β => hs β _,by intro β i y; rw [he,hc]⟩
  | some l =>
    obtain ⟨j,v,hjl,hjv,hlv⟩ := choose_two l
    obtain ⟨w,hw,ho,he⟩ := hv v
    have one : Small 20 a [andOp j l v] := by
      exact ⟨Nat.two_pow_pos _,by simpa using andOrd hjl hjv hlv⟩
    have sm : Small 20 a w := ⟨Nat.le_trans hw bound,ho⟩
    have hh := joint_small one sm
    refine ⟨j,_,⟨Nat.le_trans hh.1 large,hh.2⟩,?_,?_⟩
    · intro β
      rw [hc]
      exact spare_cond (bit_ne sz hjl) (hs β _) (hs β _)
    · intro β i y
      unfold StepAct at he ⊢
      rw [joint,Assembler.run_append,Assembler.run_append,Assembler.run_append,
        pack_and (s:=Hierarchy.s a) sz (grow a t) β j l v i,he,pack_and (s:=Hierarchy.s a) sz (grow a t) β j l v i,he,hc,hc]
      exact congrArg (fun x : State b => pack (i,x))
        (both _ _ _ _ (hs β j) (hs β l) (hs β v) (bit_ne sz hjv) (bit_ne sz hlv) y)

#print axioms spare_cond
#print axioms both
#print axioms andFire
#print axioms pack_and
#print axioms from_bare
end ReturnFocus.PortControl
