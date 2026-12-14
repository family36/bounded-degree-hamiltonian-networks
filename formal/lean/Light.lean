import Dispatch

/-! Local part of Dispatch.Gates. Move the tape left by s, apply a
    controlled local word to the exposed old interface and undo the move.
    Absent old heads are treated exactly as in Locality.gate. -/

namespace ReturnFocus.Light
open ClockCycle Locality PhysicalRing Dispatch Invariant OpCodes
open Bridge (Dye)
open PrefixMachine (one)

variable {p r k b a s E : Nat} {α : Type}

def Predicate : Op → Prop
  | .flip _ | .cnot _ _ | .toffoli _ _ _ | .swap _ _ => True
  | _ => False

def letter : Borrow.Gate Pin → Op
  | .neg t => .flip t
  | .cx a t => .cnot a t
  | .ccx a b t => .toffoli a b t

def onPins : Op → List Pin
  | .flip u => [u]
  | .cnot v u => [v,u]
  | .toffoli v w u => [v,w,u]
  | .swap u v => [u,v]
  | _ => []

def code : Op → Borrow.Word Pin
  | .flip u => [.neg u]
  | .cnot v u => [.cx v u]
  | .toffoli v w u => [.ccx v w u]
  | .swap u v => [.cx u v,.cx v u,.cx u v]
  | _ => []

theorem code_rev (g : Op) : (code g).reverse = code g := by cases g <;> rfl

theorem code_size (g : Op) : (code g).length ≤ 3 := by cases g <;> simp [code]

theorem pins_size (g : Op) : (onPins g).length ≤ 3 := by cases g <;> simp [onPins]

theorem code_ok (g : Op) (h : legal g) : Borrow.Legal (onPins g) (code g) := by
  cases g with
  | swap u v =>
    have hn : u ≠ v := h
    simp [code,onPins,Borrow.Legal,Borrow.Gate.Valid,Borrow.Gate.pins,hn,Ne.symm hn]
  | _ => simp_all [code,onPins,legal,Borrow.Legal,Borrow.Gate.Valid,Borrow.Gate.pins]

def loc (p k r : Nat) (u : Pin) : Site p k r :=
  (terminal p k r u).getD (.y 0)

def present (p k r : Nat) (u : Pin) : Prop := (terminal p k r u).isSome = true

def idx (sz : b = dim p k r) (u : Pin) : Fin b := wire sz (loc p k r u)

def Active (p k r : Nat) (us : List Pin) := ∀ u ∈ us, present p k r u

theorem term_eq {u : Pin} (h : present p k r u) :
    terminal p k r u = some (loc p k r u) := by
  unfold present at h
  unfold loc
  cases he : terminal p k r u <;> simp_all

theorem idx_ne (sz : b = dim p k r) {u v : Pin} (hu : present p k r u)
    (hv : present p k r v) (hne : u ≠ v) : idx sz u ≠ idx sz v := by
  intro h
  have he : terminal p k r u = terminal p k r v := by
    rw [term_eq hu,term_eq hv,(inject_wire sz h)]
  unfold present at hu hv
  cases u <;> cases v <;> simp [terminal] at * <;>
    (repeat' split at *) <;> simp_all

theorem lift_valid (sz : b = dim p k r) (g : Borrow.Gate Pin)
    (hg : g.Valid) (h : Active p k r g.pins) : (Route.rename (idx sz) g).Valid := by
  cases g with
  | neg _ => trivial
  | cx a u =>
    simp [Active,Borrow.Gate.pins] at h
    exact idx_ne sz h.1 h.2 hg
  | ccx a v u =>
    simp [Active,Borrow.Gate.pins] at h
    exact ⟨idx_ne sz h.1 h.2.1 hg.1,idx_ne sz h.1 h.2.2 hg.2.1,
      idx_ne sz h.2.1 h.2.2 hg.2.2⟩

theorem atomic (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : Borrow.Gate Pin) (h : Active p k r g.pins) (x : State b) :
    fire sz t β (letter g) x = (Route.rename (idx sz) g).act x := by
  apply ext_wire sz
  intro j
  rw [one]
  have iff (u : Pin) : wire sz j = idx sz u ↔ loc p k r u = j :=
    ⟨fun e => (inject_wire sz e).symm, fun e => by rw [idx,e]⟩
  cases g with
  | neg u =>
    have hu := term_eq (h u (by simp [Borrow.Gate.pins]))
    simp [letter,physicalRow,gate,hu,Route.rename,Borrow.Gate.act,Borrow.flip,iff]
    split <;> rfl
  | cx a u =>
    have hu := term_eq (h u (by simp [Borrow.Gate.pins]))
    have ha := term_eq (h a (by simp [Borrow.Gate.pins]))
    simp [letter,physicalRow,gate,hu,ha,Route.rename,Borrow.Gate.act,Borrow.flip,iff]
    split <;> simp [Row.run,source,idle,ha,idx]
  | ccx a v u =>
    have hu := term_eq (h u (by simp [Borrow.Gate.pins]))
    have ha := term_eq (h a (by simp [Borrow.Gate.pins]))
    have hv := term_eq (h v (by simp [Borrow.Gate.pins]))
    simp [letter,physicalRow,gate,hu,ha,hv,Route.rename,Borrow.Gate.act,Borrow.flip,iff]
    split <;> simp [Row.run,source,idle,ha,hv,idx]

theorem inactive (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : Op) (hg : Predicate g) (h : ¬ Active p k r (onPins g)) :
    fire sz t β g = id := by
  funext x
  apply ext_wire sz
  intro j
  rw [one,id_eq]
  have bad (u a d : Pin) (f : Bool → Bool → Bool → Bool)
      (he : present p k r u → present p k r a → present p k r d →
        Active p k r (onPins g)) : gate j u a d f = idle := by
    unfold gate
    split
    next hu =>
      exact False.elim (h (he (by simp [present,hu.1]) hu.2.1 hu.2.2))
    next => rfl
  cases g with
  | flip u =>
    rw [physicalRow,bad _ _ _ _ (by simp [Active,onPins])]
    rfl
  | cnot a u =>
    rw [physicalRow,bad _ _ _ _ (by simp [Active,onPins]; grind)]
    rfl
  | toffoli a v u =>
    rw [physicalRow,bad _ _ _ _ (by simp [Active,onPins]; grind)]
    rfl
  | swap u v =>
    rw [physicalRow]
    split <;> rw [bad _ _ _ _ (by simp [Active,onPins]; grind)] <;> rfl
  | _ => contradiction

theorem swap3 [DecidableEq α] (i j : α) (hne : i ≠ j) (x : Borrow.State α) :
    Borrow.run [.cx i j,.cx j i,.cx i j] x = x ∘ Route.exchange i j := by
  funext u
  by_cases hi : i = u
  · subst u
    simp only [Borrow.run,Borrow.Gate.act,Function.comp_apply,Route.ex_left,
      Borrow.flip_same,Borrow.flip_other hne]
    cases x i <;> cases x j <;> rfl
  · by_cases hj : j = u
    · subst u
      simp only [Borrow.run,Borrow.Gate.act,Function.comp_apply,Route.ex_right,
        Borrow.flip_same,Borrow.flip_other hne,Borrow.flip_other (Ne.symm hne)]
      cases x i <;> cases x j <;> rfl
    · simp only [Borrow.run,Borrow.Gate.act,Function.comp_apply,Route.ex_other hi hj,
        Borrow.flip_other (Ne.symm hi),Borrow.flip_other (Ne.symm hj)]

theorem active_fire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (g : Op) (hg : Predicate g) (hl : legal g) (h : Active p k r (onPins g)) (x : State b) :
    fire sz t β g x = Borrow.run ((code g).map (Route.rename (idx sz))) x := by
  cases g with
  | flip u => exact atomic sz t β (.neg u) h x
  | cnot a u => exact atomic sz t β (.cx a u) h x
  | toffoli a v u => exact atomic sz t β (.ccx a v u) h x
  | swap u v =>
    have hu := h u (by simp [onPins])
    have hv := h v (by simp [onPins])
    have hne := idx_ne sz hu hv hl
    change _ = Borrow.run [.cx (idx sz u) (idx sz v),.cx (idx sz v) (idx sz u),
      .cx (idx sz u) (idx sz v)] x
    rw [swap3 _ _ hne]
    apply ext_wire sz
    intro j
    have iff (a : Pin) : idx sz a = wire sz j ↔ loc p k r a = j :=
      ⟨fun e => inject_wire sz e,fun e => by rw [idx,e]⟩
    rw [one]
    simp only [physicalRow,gate,term_eq hu,term_eq hv,Option.some.injEq,
      Option.isSome_some,and_true,Function.comp_apply,Route.exchange,iff]
    split <;> (try split) <;> simp [Row.run,idle,source,term_eq hu,term_eq hv,idx]
  | _ => contradiction

/- The controlled version of a gate. The four Toffolis are exactly the
   three-control case of Borrow.compile. -/

def guard (z d : α) : Borrow.Gate α → Borrow.Word α
  | .neg u => [.cx z u]
  | .cx a u => [.ccx z a u]
  | .ccx a b u => [.ccx a b d,.ccx d z u,.ccx a b d,.ccx d z u]

theorem guard_map (f : Pin → Fin b) (z d : Pin) (g : Borrow.Gate Pin) :
    (guard z d g).map (Route.rename f) =
      guard (f z) (f d) (Route.rename f g) := by cases g <;> rfl

theorem guard_ok (z d : Pin) (g : Borrow.Gate Pin) (hg : g.Valid)
    (hz : z ∉ g.pins) (hd : d ∉ g.pins) (hne : z ≠ d) :
    Borrow.Legal (z::d::g.pins) (guard z d g) := by
  cases g <;> simp only [Borrow.Gate.Valid,Borrow.Gate.pins,List.mem_cons,
      List.not_mem_nil,or_false,not_or] at hg hz hd <;>
    simp [guard,Borrow.Legal,Borrow.Gate.Valid,Borrow.Gate.pins] <;> grind

theorem guard_eq [DecidableEq α] (z d : α) (g : Borrow.Gate α)
    (hg : g.Valid) (hz : z ∉ g.pins) (hd : d ∉ g.pins) (hne : z ≠ d) (x : Borrow.State α) :
    Borrow.run (guard z d g) x = if x z then g.act x else x := by
  cases g with
  | neg u =>
    funext i
    cases he : x z <;> simp [guard,Borrow.run,Borrow.Gate.act,he,Borrow.flip]
  | cx a u =>
    funext i
    cases he : x z <;> simp [guard,Borrow.run,Borrow.Gate.act,he,Borrow.flip]
  | ccx a b u =>
    have h : (u::d::[a,b,z]).Nodup := by
      simp [Borrow.Gate.pins] at hz hd
      simp [Borrow.Gate.Valid] at hg
      simp [List.nodup_cons]
      grind
    have heq : guard z d (.ccx a b u) = Borrow.compile [a,b,z] u d := by
      simp [guard,Borrow.compile,Borrow.build]
    rw [heq]
    funext i
    rw [Borrow.compile_eq _ _ _ h]
    cases he : x z <;> simp [Borrow.Gate.act,he,Borrow.flip]

def Clean (z : Fin b) (w : Borrow.Word (Fin b)) := ∀ g ∈ w, z ∉ g.pins

theorem hold_gate (z : Fin b) (g : Borrow.Gate (Fin b)) (h : z ∉ g.pins)
    (x : State b) : g.act x z = x z := by
  cases g <;> simp [Borrow.Gate.pins] at h <;>
    simp [Borrow.Gate.act,Borrow.flip,h] <;> grind

theorem commute_gate (z : Fin b) (g : Borrow.Gate (Fin b)) (h : z ∉ g.pins)
    (x : State b) : toggle z (g.act x) = g.act (toggle z x) := by
  funext i
  by_cases hi : i = z
  · subst i
    rw [toggle_at,hold_gate _ _ h,hold_gate _ _ h,toggle_at]
  · cases g <;> simp [Borrow.Gate.pins] at h <;>
      simp [Borrow.Gate.act,Borrow.flip,toggle,hi] <;> grind

theorem hold (z : Fin b) (w : Borrow.Word (Fin b)) (h : Clean z w) (x : State b) :
    Borrow.run w x z = x z := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [Borrow.run,ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)),hold_gate z g (h _ (by simp))]

theorem commute (z : Fin b) (w : Borrow.Word (Fin b)) (h : Clean z w) (x : State b) :
    toggle z (Borrow.run w x) = Borrow.run w (toggle z x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [Borrow.run,ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)),
      commute_gate z g (h _ (by simp)),Borrow.run]

theorem guard_word (z d : Fin b) (w : Borrow.Word (Fin b)) (hw : ∀ g ∈ w, g.Valid)
    (hz : Clean z w) (hd : Clean d w) (hne : z ≠ d) (x : State b) :
    Borrow.run (w.flatMap (guard z d)) x = controlled z (Borrow.run w) x := by
  induction w generalizing x with
  | nil => simp [controlled,Borrow.run]
  | cons g w ih =>
    have h := hz g List.mem_cons_self
    rw [List.flatMap_cons,Borrow.run_append,guard_eq _ _ _ (hw _ List.mem_cons_self)
      h (hd _ List.mem_cons_self) hne,
      ih (fun a ha => hw _ (List.mem_cons_of_mem _ ha))
        (fun a ha => hz _ (List.mem_cons_of_mem _ ha))
        (fun a ha => hd _ (List.mem_cons_of_mem _ ha))]
    cases he : x z <;> simp [controlled,Borrow.run,hold_gate z g h,he]

def assigned (sz : b = dim p k r) (w : Borrow.Word Pin) :=
  w.map (Route.rename (idx sz))

theorem assigned_valid (sz : b = dim p k r) (g : Op) (h : legal g)
    (hu : Active p k r (onPins g)) : ∀ q ∈ assigned sz (code g), q.Valid := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hj' := code_ok g h j hj
  exact lift_valid sz j hj'.1 (fun a ha => hu a (hj'.2 a ha))

theorem assigned_clean (sz : b = dim p k r) (g : Op) (h : legal g)
    (hu : Active p k r (onPins g)) (z : Port) (hz : Pin.y z ∉ onPins g) :
    Clean (CellBit sz z) (assigned sz (code g)) := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hp : (Route.rename (idx sz) j).pins = j.pins.map (idx sz) := by cases j <;> rfl
  rw [hp]
  intro hm
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
  have hv' := (code_ok g h j hj).2 v hv
  have hn : v ≠ .y z := fun e => hz (e ▸ hv')
  exact idx_ne sz (hu v hv') (show present p k r (.y z) from rfl) hn he

def asPort : Pin → Port
  | .y h => h
  | _ => 0

theorem fresh (l : List Pin) (hl : l.length < 64) : ∃ j : Port, Pin.y j ∉ l := by
  obtain ⟨j,hj⟩ := CarryLeaf.fresh (l.map asPort) (by simpa using hl)
  exact ⟨j,fun h => hj (List.mem_map.mpr ⟨.y j,h,rfl⟩)⟩

def guardedWord (z d : Port) (g : Op) := (code g).flatMap (guard (.y z) (.y d))

theorem guardedWord_size (z d : Port) (g : Op) : (guardedWord z d g).length ≤ 12 := by
  cases g <;> simp [guardedWord,code,guard]

theorem assigned_guarded (sz : b = dim p k r) (z d : Port) (g : Op) :
    assigned sz (guardedWord z d g) =
      (assigned sz (code g)).flatMap (guard (CellBit sz z) (CellBit sz d)) := by
  unfold guardedWord assigned
  induction code g with
  | nil => rfl
  | cons q w ih =>
    rw [List.flatMap_cons,List.map_append,guard_map,ih,List.map_cons,List.flatMap_cons]
    rfl

theorem guardedWord_ok (z d : Port) (g : Op) (h : legal g)
    (hz : Pin.y z ∉ onPins g) (hd : Pin.y d ∉ onPins g) (hne : z ≠ d) :
    Borrow.Legal (.y z :: .y d :: onPins g) (guardedWord z d g) := by
  intro q hq
  obtain ⟨j,hj,hq'⟩ := List.mem_flatMap.mp hq
  have hp := code_ok g h j hj
  have ok := guard_ok (.y z) (.y d) j hp.1 (fun e => hz (hp.2 _ e))
    (fun e => hd (hp.2 _ e)) (by simp [hne])
  apply (ok.enlarge ?_) q hq'
  intro v hv
  simp only [List.mem_cons] at hv ⊢
  exact hv.imp_right (fun f => f.imp_right (hp.2 v))

/-- Local controlled code with an unused port z. Both z and the
    three-control helper d are taken from the existing port bank. -/
theorem small_word (sz : b = dim p k r) (t : Taps p k) (g : Op)
    (hg : Predicate g) (ho : Ordinary g) :
    ∃ (z : Port) (w : Borrow.Word Pin), w.length ≤ 12 ∧
      (∀ q ∈ w, q.Valid ∧ Active p k r q.pins) ∧
      (∀ β, Spare (CellBit sz z) (fire sz t β g)) ∧
      ∀ β x, Borrow.run (assigned sz w) x =
        controlled (CellBit sz z) (fire sz t β g) x := by
  by_cases hu : Active p k r (onPins g)
  · have hn := pins_size g
    obtain ⟨z,hz⟩ := fresh (onPins g) (by omega)
    obtain ⟨d,hd⟩ := fresh (.y z :: onPins g) (by rw [List.length_cons]; omega)
    simp only [List.mem_cons,Pin.y.injEq,not_or] at hd
    have hne := Ne.symm hd.1
    have hwp := guardedWord_ok z d g ho.2 hz hd.2 hne
    have hvalid := assigned_valid sz g ho.2 hu
    have hclean := assigned_clean sz g ho.2 hu z hz
    have hact (β : Dye) : fire sz t β g = Borrow.run (assigned sz (code g)) :=
      funext (active_fire sz t β g hg ho.2 hu)
    refine ⟨z,guardedWord z d g,guardedWord_size _ _ _,?_,?_,?_⟩
    · intro q hq
      refine ⟨(hwp q hq).1,?_⟩
      intro u hv
      have hv' := (hwp q hq).2 _ hv
      simp only [List.mem_cons] at hv'
      rcases hv' with rfl | rfl | hv'
      · rfl
      · rfl
      · exact hu u hv'
    · intro β
      rw [hact]
      refine ⟨?_,hold _ _ hclean,commute _ _ hclean⟩
      intro x
      have hs := Borrow.run_reverse _ hvalid x
      rw [assigned,← List.map_reverse,code_rev] at hs
      exact hs
    · intro β x
      rw [hact,assigned_guarded]
      exact guard_word _ _ _ hvalid hclean (assigned_clean sz g ho.2 hu d hd.2)
        ((inject_wire sz).ne (by simp [hne])) x
  · refine ⟨0,[],Nat.zero_le _,by simp,?_,?_⟩
    · intro β
      rw [inactive sz t β g hg hu]
      exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    · intro β x
      rw [inactive sz t β g hg hu]
      simp [assigned,Borrow.run,controlled]

/-! A full-tape rotation bringing the old head to the new terminal.
    Clock width s can be unrelated to the length of the old tape. -/

def bounce (d : Bool) : Site p k r → Site p k r
  | .tape j => .tape (mirror j d)
  | u => u

def advance : Nat → Site p k r → Site p k r
  | 0,j => j
  | l+1,j => bounce true (bounce false (advance l j))

def retreat : Nat → Site p k r → Site p k r
  | 0,j => j
  | l+1,j => retreat l (bounce false (bounce true j))

@[simp] theorem bounce_twice (d : Bool) (j : Site p k r) :
    bounce d (bounce d j) = j := by cases j <;> simp [bounce,Route.mirror_twice]

@[simp] theorem backward (l : Nat) (j : Site p k r) :
    retreat l (advance l j) = j := by
  induction l with
  | zero => rfl
  | succ l ih => simp [advance,retreat,ih]

@[simp] theorem forward (l : Nat) (j : Site p k r) :
    advance l (retreat l j) = j := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih => simp [advance,retreat,ih]

theorem head_at (l : Nat) (hl : l < k+r) (h : 0 < k+r) :
    advance l (.tape ⟨0,h⟩ : Site p k r) = .tape ⟨l,hl⟩ := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [advance,ih (by omega)]
    exact congrArg Site.tape (Route.mirror_next ⟨l,by omega⟩ hl)

@[simp] theorem port_at (l : Nat) (z : Port) :
    advance l (.y z : Site p k r) = .y z := by
  induction l with
  | zero => rfl
  | succ l ih => rw [advance,ih]; rfl

@[simp] theorem cell_at (l : Nat) (i : Cell p) (high : Bool) :
    advance l (.cell i high : Site p k r) = .cell i high := by
  induction l with
  | zero => rfl
  | succ l ih => rw [advance,ih]; rfl

def reindex (sz : b = dim p k r) (f : Site p k r → Site p k r) (j : Fin b) : Fin b :=
  wire sz (f (decode p k r (j.cast sz)))

@[simp] theorem at_wire (sz : b = dim p k r) (f : Site p k r → Site p k r)
    (j : Site p k r) : reindex sz f (wire sz j) = wire sz (f j) := by
  simp [reindex,wire,decode_encode]

theorem index_inj (sz : b = dim p k r) (l : Nat) :
    Function.Injective (reindex sz (advance l)) := by
  have h (i : Fin b) : reindex sz (retreat l) (reindex sz (advance l) i) = i := by
    simp [reindex,wire,decode_encode,encode_decode]
  intro i j he
  rw [← h i,← h j,he]

def reflection (d : Bool) : Op := .heavy none (.tapeMirror d)

theorem step (sz : b = dim p k r) (t : Taps p k) (β : Dye) (d : Bool)
    (x : State b) (j : Site p k r) :
    fire sz t β (reflection d) x (wire sz j) = x (wire sz (bounce d j)) := by
  rw [one]
  cases j <;> cases d <;> rfl

def expose : Nat → List Op
  | 0 => []
  | l+1 => reflection true :: reflection false :: expose l

def undo : Nat → List Op
  | 0 => []
  | l+1 => undo l ++ [reflection false,reflection true]

theorem run_expose_at (sz : b = dim p k r) (t : Taps p k) (β : Dye) (l : Nat)
    (x : State b) (j : Site p k r) :
    Assembler.run (fire sz t) β (expose l) x (wire sz j) = x (wire sz (advance l j)) := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    rw [expose,Assembler.run,List.map_cons,List.map_cons,Carry.runOps,
      Carry.runOps,← Assembler.run,ih,step,step,advance]

theorem run_undo_at (sz : b = dim p k r) (t : Taps p k) (β : Dye) (l : Nat)
    (x : State b) (j : Site p k r) :
    Assembler.run (fire sz t) β (undo l) x (wire sz j) = x (wire sz (retreat l j)) := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih =>
    rw [undo,Assembler.run_append]
    change fire sz t β (reflection true)
      (fire sz t β (reflection false) (Assembler.run (fire sz t) β (undo l) x)) (wire sz j) = _
    rw [step,step,ih,retreat]

theorem run_expose (sz : b = dim p k r) (t : Taps p k) (β : Dye) (l : Nat)
    (x : State b) :
    Assembler.run (fire sz t) β (expose l) x = x ∘ reindex sz (advance l) := by
  apply ext_wire sz
  intro j
  rw [run_expose_at,Function.comp_apply,at_wire]

theorem run_undo (sz : b = dim p k r) (t : Taps p k) (β : Dye) (l : Nat)
    (x : State b) :
    Assembler.run (fire sz t) β (undo l) (x ∘ reindex sz (advance l)) = x := by
  apply ext_wire sz
  intro j
  rw [run_undo_at,Function.comp_apply,at_wire,forward]

theorem idx_extend (sz : b = dim p k r) (s : Nat) (u : Pin) (h : present p k r u) :
    reindex (extend sz s) (advance s) (idx (extend sz s) u) = (idx sz u).natAdd s := by
  rw [idx,idx,at_wire,← old_wire]
  apply congrArg (wire (extend sz s))
  cases u with
  | y j => exact port_at s j
  | lo => exact cell_at s _ _
  | hi => exact cell_at s _ _
  | head =>
    have hp : 0 < k+r := by simpa [present,terminal] using h
    have hn : 0 < s+k+r := by omega
    simp only [loc,terminal,hp,hn,↓reduceDIte,Option.getD_some,old]
    exact head_at s (by omega) hn

theorem present_extend (s : Nat) (u : Pin) (h : present p k r u) : present p (s+k) r u := by
  cases u with
  | head =>
    have hp : 0 < k+r := by simpa [present,terminal] using h
    simp [present,terminal,show 0 < s+k+r by omega]
  | _ => rfl

/-! Exact transport of every active old pin, through a packed physical state. -/

theorem relocate (m : Fin b → Fin b) (hm : Function.Injective m)
    (g : Borrow.Gate (Fin b)) (x : State b) :
    g.act (x ∘ m) = (Route.rename m g).act x ∘ m := by
  funext i
  have iff (j : Fin b) : m i = m j ↔ i = j := ⟨fun e => hm e,congrArg m⟩
  cases g <;> simp only [Route.rename,Borrow.Gate.act,Borrow.flip,Function.comp_apply,iff]

theorem pack_gate (i : Fin (2^s)) (g : Borrow.Gate (Fin b)) (y : State b) :
    (Route.rename (Fin.natAdd s) g).act (pack (i,y)) = pack (i,g.act y) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    have ne (q : Fin b) : j.castAdd b ≠ q.natAdd s := by
      intro e
      have h := congrArg Fin.val e
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h
      omega
    cases g <;> simp [pack,Route.rename,Borrow.Gate.act,Borrow.flip,Fin.addCases_left,ne]
  | right j =>
    have iff (q : Fin b) : j.natAdd s = q.natAdd s ↔ j = q := by
      simp [Fin.ext_iff]
    cases g <;> simp only [pack,Route.rename,Borrow.Gate.act,Borrow.flip,Fin.addCases_right,iff]

theorem lift_gate (sz : b = dim p k r) (s : Nat) (g : Borrow.Gate Pin)
    (h : Active p k r g.pins) :
    Route.rename (reindex (extend sz s) (advance s)) (Route.rename (idx (extend sz s)) g) =
      Route.rename (Fin.natAdd s) (Route.rename (idx sz) g) := by
  have he (u : Pin) (hu : u ∈ g.pins) := idx_extend sz s u (h u hu)
  cases g <;> simp_all [Route.rename,Borrow.Gate.pins]

theorem lifted_one (sz : b = dim p k r) (t' : Taps p (s+k)) (β : Dye)
    (g : Borrow.Gate Pin) (h : Active p k r g.pins) (i : Fin (2^s)) (y : State b) :
    fire (extend sz s) t' β (letter g) (pack (i,y) ∘ reindex (extend sz s) (advance s)) =
      pack (i,(Route.rename (idx sz) g).act y) ∘ reindex (extend sz s) (advance s) := by
  have h' : Active p (s+k) r g.pins :=
    fun u hu => present_extend s u (h u hu)
  rw [atomic _ _ _ _ h',relocate _ (index_inj _ _),lift_gate sz s g h,pack_gate]

theorem lifted_word (sz : b = dim p k r) (t' : Taps p (s+k)) (β : Dye)
    (w : Borrow.Word Pin) (h : ∀ g ∈ w, g.Valid ∧ Active p k r g.pins)
    (i : Fin (2^s)) (y : State b) :
    Assembler.run (fire (extend sz s) t') β (w.map letter)
        (pack (i,y) ∘ reindex (extend sz s) (advance s)) =
      pack (i,Borrow.run (assigned sz w) y) ∘ reindex (extend sz s) (advance s) := by
  induction w generalizing y with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons,Assembler.run,List.map_cons,Carry.runOps,← Assembler.run,
      lifted_one sz t' β g (h g List.mem_cons_self).2,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    rfl

def physical (s : Nat) (w : Borrow.Word Pin) := expose s ++ w.map letter ++ undo s

theorem physical_eq (sz : b = dim p k r) (t' : Taps p (s+k)) (β : Dye)
    (w : Borrow.Word Pin) (h : ∀ g ∈ w, g.Valid ∧ Active p k r g.pins)
    (i : Fin (2^s)) (y : State b) :
    Assembler.run (fire (extend sz s) t') β (physical s w) (pack (i,y)) =
      pack (i,Borrow.run (assigned sz w) y) := by
  rw [physical,Assembler.run_append,Assembler.run_append,run_expose,
    lifted_word sz t' β _ h,run_undo]

theorem physical_size (s : Nat) (w : Borrow.Word Pin) :
    (physical s w).length = 4*s + w.length := by
  have hu (l : Nat) : (expose l).length = 2*l := by
    induction l with
    | zero => rfl
    | succ l ih => rw [expose,List.length_cons,List.length_cons,ih]; omega
  have hv (l : Nat) : (undo l).length = 2*l := by
    induction l with
    | zero => rfl
    | succ l ih => simp only [undo,List.length_append,List.length_cons,List.length_nil,ih]; omega
  rw [physical,List.length_append,List.length_append,List.length_map,hu,hv]
  omega

theorem reflected (d : Bool) : Ordinary (reflection d) := by
  simp [Ordinary,reflection,legal]

theorem physical_ordinary (s : Nat) (w : Borrow.Word Pin) (h : ∀ g ∈ w, g.Valid) :
    ∀ g ∈ physical s w, Ordinary g := by
  have hu (l : Nat) : ∀ g ∈ expose l, Ordinary g := by
    induction l with
    | zero => simp [expose]
    | succ l ih =>
      simp only [expose,List.forall_mem_cons]
      exact ⟨reflected _, reflected _, ih⟩
  have hv (l : Nat) : ∀ g ∈ undo l, Ordinary g := by
    induction l with
    | zero => simp [undo]
    | succ l ih =>
      simp only [undo,List.forall_mem_append,List.forall_mem_cons]
      exact ⟨ih,reflected _,reflected _,by simp⟩
  simp only [physical,List.forall_mem_append]
  refine ⟨⟨hu s,?_⟩,hv s⟩
  intro g hg
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
  have h' := h q hq
  cases q <;> simp_all only [letter,Ordinary,legal,Borrow.Gate.Valid] <;> simp_all

theorem gates (hE : 44 ≤ E) :
  ∀ p r a k b (sz : b = dim p k r) (t : Taps p k), Free a t → 0 < a → 2*a+5 ≤ p →
    ∀ g, Predicate g → Ordinary g → ∃ (z : Port) (v : List Op), Small E a v ∧
      (∀ β, Spare (CellBit sz z) (fire sz t β g)) ∧
      ∀ β (i : Fin (2^(Hierarchy.s a))) y,
        Assembler.run (StepAct a sz t) β v (pack (i,y)) =
          pack (i,controlled (CellBit sz z) (fire sz t β g) y) := by
  intro p r a k b sz t _ _ _ g hg ho
  obtain ⟨z,w,hw,hv,hsp,hc⟩ := small_word sz t g hg ho
  refine ⟨z,physical (Hierarchy.s a) w,⟨?_,physical_ordinary _ _ (fun q h => (hv q h).1)⟩,hsp,?_⟩
  · have hs : 1 ≤ Hierarchy.s a := by
      unfold Hierarchy.s
      have : 0 < 3^a := Nat.pow_pos (by decide)
      omega
    have hp := pow_cost (E:=E) (c:=4) (d:=1) (by omega) a
    rw [Nat.pow_one] at hp
    rw [physical_size]
    omega
  · intro β i y
    exact (physical_eq sz (grow a t) β w hv i y).trans (congrArg (fun u => pack (i,u)) (hc β y))

#print axioms inactive
#print axioms active_fire
#print axioms swap3
#print axioms guard_eq
#print axioms guard_word
#print axioms small_word
#print axioms idx_extend
#print axioms run_expose
#print axioms run_undo
#print axioms physical_eq
#print axioms physical_size
#print axioms physical_ordinary
#print axioms gates

end ReturnFocus.Light
