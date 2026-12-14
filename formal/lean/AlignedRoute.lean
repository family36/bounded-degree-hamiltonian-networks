import Route

/-!
Fixed-width local time for the base router. Each Borrow.Gate takes
eight equal blocks: ports 0,1,2; one central gate; ports 2,1,0; idle.
Missing visits and self-accesses are entirely idle. The readout uses
only a constant-size plan, interval tests and parity; no prefix scan.
-/
namespace ReturnFocus.AlignedRoute
open ClockCycle
open Locality (Op Port Pin Site Taps machine)
open Bridge (Dye)
open OpCodes (legal)
open Route (n Pos sz π rename site access exchange central reflOp advance restore visit)

variable {p r : Nat}

abbrev Gate (p r : Nat) := Borrow.Gate (Fin (n p r))
abbrev Slot (p r : Nat) := Option (Gate p r)

def d (p : Nat) := 2*p+9
def stride (p : Nat) := 2^(2*p+6)

theorem stride_pos (p : Nat) : 0 < stride p := Nat.two_pow_pos _

theorem eight (p : Nat) : 8 * stride p = 2^(d p) := by
  rw [d,show 2*p+9 = 3+(2*p+6) by omega,Nat.pow_add]
  rfl

theorem fits (hr : r < 10*3^p) : 4*(3^p+r)+1 ≤ stride p := by
  have h : 3^p ≤ 2^(2*p) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [stride,Nat.pow_add]
  omega

inductive Part (p r : Nat)
  | idle
  | arm (h : Port) (i : Pos p r)
  | center (g : Borrow.Gate Port)

def fragment : Part p r → List Op
  | .idle => []
  | .arm h i => access h i
  | .center g => [central g]

def chunk (q : Part p r) : List Op :=
  fragment q ++ List.replicate (stride p - (fragment q).length) Op.nop

def plan : Option (Borrow.Gate (Pos p r)) → List (Part p r)
  | none => [.idle,.idle,.idle,.idle,.idle,.idle,.idle,.idle]
  | some (.neg i) =>
    [.arm 0 i,.idle,.idle,.center (.neg 0),.idle,.idle,.arm 0 i,.idle]
  | some (.cx a i) =>
    let a' := exchange (.y 0) i a
    [.arm 0 i,.arm 1 a',.idle,.center (.cx 1 0),.idle,.arm 1 a',.arm 0 i,.idle]
  | some (.ccx a b i) =>
    let a' := exchange (.y 0) i a
    let b' := exchange (.y 1) a' (exchange (.y 0) i b)
    [.arm 0 i,.arm 1 a',.arm 2 b',.center (.ccx 1 2 0),.arm 2 b',.arm 1 a',.arm 0 i,.idle]

def parts (p r : Nat) (g : Slot p r) : List (Part p r) :=
  plan (g.map (rename (site p r)))

def slot (p r : Nat) (g : Slot p r) : List Op := (parts p r g).flatMap chunk

def word (p r : Nat) (w : Borrow.Word (Fin (n p r))) : List Op :=
  w.flatMap (fun g => slot p r (some g))

theorem parts_length (p r : Nat) (g : Slot p r) : (parts p r g).length = 8 := by
  cases g with
  | none => rfl
  | some a => cases a <;> rfl

theorem parts_flat (p r : Nat) (g : Gate p r) :
    (parts p r (some g)).flatMap fragment = Route.lower p r g := by
  cases g <;> simp [parts,rename,plan,fragment,Route.lower,Route.routeGate,
    Route.through,List.append_assoc]

theorem chunk_size (hr : r < 10*3^p) (q : Part p r) : (chunk q).length = stride p := by
  have hh : (fragment q).length ≤ stride p := by
    cases q with
    | arm h i => exact Nat.le_trans (Route.access_size h i) (fits hr)
    | center _ => exact stride_pos p
    | idle => exact Nat.zero_le _
  rw [chunk,List.length_append,List.length_replicate,Nat.add_sub_of_le hh]

theorem uniform_length {α : Type} {q : Nat} (f : α → List Op)
    (hf : ∀ x, (f x).length = q) (xs : List α) :
    (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,hf,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem slot_size (hr : r < 10*3^p) (g : Slot p r) :
    (slot p r g).length = 2^(d p) := by
  rw [slot,uniform_length _ (chunk_size hr),parts_length,eight]

theorem word_size (hr : r < 10*3^p) (w : Borrow.Word (Fin (n p r))) :
    (word p r w).length = w.length*2^(d p) :=
  uniform_length _ (fun g => slot_size hr (some g)) w

theorem slot_ordinary (p r : Nat) (g : Slot p r) :
    ∀ u ∈ slot p r g, u ≠ .ring ∧ legal u := by
  intro u hu
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hu
  rcases List.mem_append.mp h with h|h
  · have hm : u ∈ (parts p r g).flatMap fragment := List.mem_flatMap.mpr ⟨q,hq,h⟩
    cases g with
    | none => simp [parts,plan,fragment] at hm
    | some g =>
      rw [parts_flat] at hm
      exact Route.lower_ordinary p r g u hm
  · have he := (List.mem_replicate.mp h).2
    subst u
    simp [legal]

theorem word_ordinary (p r : Nat) (w : Borrow.Word (Fin (n p r))) :
    ∀ u ∈ word p r w, u ≠ .ring ∧ legal u := by
  intro u hu
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hu
  exact slot_ordinary p r (some g) u h

private theorem idle_play (t : Taps p 0) (β : Dye) (j : Nat) (x : Route.Bits p r) :
    Route.play t β (List.replicate j Op.nop) x = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,Route.play]
    exact ih

theorem chunk_run (t : Taps p 0) (β : Dye) (qs : List (Part p r))
    (y : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (qs.flatMap chunk) y =
      Assembler.run (machine (sz p r) t id).act β (qs.flatMap fragment) y := by
  apply Route.read_inj
  rw [Route.read_run,Route.read_run]
  generalize Route.read p r y = x
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,Route.play_append,Route.play_append,
      chunk,Route.play_append,idle_play,ih]

theorem slot_run (p r : Nat) (t : Taps p 0) (β : Dye) (g : Gate p r)
    (y : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (slot p r (some g)) y =
      Assembler.run (machine (sz p r) t id).act β (Route.lower p r g) y := by
  rw [slot,chunk_run,parts_flat]

theorem none_run (p r : Nat) (t : Taps p 0) (β : Dye) (y : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (slot p r none) y = y := by
  rw [slot,chunk_run]
  rfl

theorem translation (_hr : r < 10*3^p) (t : Taps p 0) (β : Dye)
    (g : Gate p r) (hg : g.Valid) (x : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (slot p r (some g)) (π p r x) =
      π p r (g.act x) := by
  rw [slot_run,Route.translation _ _ _ _ _ hg]

theorem word_run (p r : Nat) (t : Taps p 0) (β : Dye)
    (w : Borrow.Word (Fin (n p r))) (y : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (word p r w) y =
      Assembler.run (machine (sz p r) t id).act β (w.flatMap (Route.lower p r)) y := by
  induction w generalizing y with
  | nil => rfl
  | cons g w ih =>
    rw [word,List.flatMap_cons,List.flatMap_cons,Assembler.run_append,
      Assembler.run_append,slot_run]
    exact ih _

theorem word_translation (_hr : r < 10*3^p) (t : Taps p 0) (β : Dye)
    (w : Borrow.Word (Fin (n p r))) (hw : ∀ g ∈ w, g.Valid)
    (x : State (n p r)) :
    Assembler.run (machine (sz p r) t id).act β (word p r w) (π p r x) =
      π p r (Borrow.run w x) := by
  rw [word_run,Route.word_translation _ _ _ _ _ hw]

/-- A total block-indexing lemma: even requests past the end are covered. -/
theorem uniform_at {α : Type} {q : Nat} (hq : 0 < q) (f : α → List Op)
    (hf : ∀ x, (f x).length = q) (xs : List α) (j : Nat) :
    ((xs.flatMap f)[j]?).getD .nop =
      match xs[j/q]? with
      | none => .nop
      | some x => ((f x)[j%q]?).getD .nop := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    by_cases h : j < q
    · rw [List.getElem?_append_left (show j < (f x).length by rwa [hf]),
        Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
      rfl
    · have hh : q ≤ j := by omega
      rw [List.getElem?_append_right (show (f x).length ≤ j by rwa [hf]),hf,
        Nat.div_eq_sub_div hq hh,Nat.mod_eq_sub_mod hh,List.getElem?_cons_succ]
      exact ih _

theorem chunk_at (q : Part p r) (j : Nat) :
    ((chunk q)[j]?).getD .nop = ((fragment q)[j]?).getD .nop := by
  rw [chunk]
  by_cases h : j < (fragment q).length
  · rw [List.getElem?_append_left h]
  · have hh := Nat.le_of_not_gt h
    rw [List.getElem?_append_right hh,List.getElem?_eq_none hh,List.getElem?_replicate]
    split <;> rfl

private theorem alternating (w : Nat → List Op) (a b : Op)
    (zero : w 0 = []) (succ : ∀ k, w (k+1) = a :: b :: w k) (k j : Nat) :
    (w k).length = 2*k ∧
    ((w k)[j]?).getD .nop = if j < 2*k then (if j%2 = 0 then a else b) else .nop := by
  induction k generalizing j with
  | zero => simp [zero]
  | succ k ih =>
    rw [succ,List.length_cons,List.length_cons,(ih 0).1]
    refine ⟨by omega,?_⟩
    match j with
    | 0 => rw [ite_eq_left (by omega)]; rfl
    | 1 => rw [ite_eq_left (by omega)]; rfl
    | j+2 =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,(ih j).2,Nat.add_mod_right]
      by_cases h : j < 2*k
      · rw [ite_eq_left h,ite_eq_left (show j+2 < 2*(k+1) by omega)]
      · rw [ite_eq_right h,ite_eq_right (show ¬j+2 < 2*(k+1) by omega)]

theorem advance_at (d : Bool) (k j : Nat) :
    (advance d k).length = 2*k ∧
    ((advance d k)[j]?).getD .nop =
      if j < 2*k then reflOp d (decide (j%2 = 0)) else .nop := by
  have h := alternating (advance d) (reflOp d true) (reflOp d false) rfl
    (fun _ => rfl) k j
  by_cases he : j%2 = 0 <;> simpa [he] using h

theorem restore_at (d : Bool) (k j : Nat) :
    (restore d k).length = 2*k ∧
    ((restore d k)[j]?).getD .nop =
      if j < 2*k then reflOp d (decide (j%2 ≠ 0)) else .nop := by
  have hs (l : Nat) : restore d (l+1) = reflOp d false :: reflOp d true :: restore d l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      conv => lhs; rw [restore,ih]
      rfl
  have h := alternating (restore d) (reflOp d false) (reflOp d true) rfl hs k j
  by_cases he : j%2 = 0 <;> simpa [he] using h

/-- Both alternating stretches use the same *absolute* parity:
    the exchange at offset 2*k makes the first return reflection odd. -/
def visitAt (h : Port) (u : Pin) (d : Bool) (k j : Nat) : Op :=
  if j = 2*k then .swap (.y h) u
  else if j < 4*k+1 then reflOp d (decide (j%2 = 0)) else .nop

theorem visit_at (h : Port) (u : Pin) (d : Bool) (k j : Nat) :
    ((visit h u d k)[j]?).getD .nop = visitAt h u d k j := by
  have ha := (advance_at d k j).1
  have hp : (advance d k ++ [Op.swap (.y h) u]).length = 2*k+1 := by
    rw [List.length_append,ha]; rfl
  rw [visit,visitAt]
  by_cases hj : j < 2*k
  · rw [List.getElem?_append_left (by omega : j < (advance d k ++ [Op.swap (.y h) u]).length),
      List.getElem?_append_left (show j < (advance d k).length by omega),
      (advance_at d k j).2,ite_eq_left hj,ite_eq_right (by omega : j ≠ 2*k),
      ite_eq_left (by omega : j < 4*k+1)]
  by_cases he : j = 2*k
  · rw [List.getElem?_append_left (by omega : j < (advance d k ++ [Op.swap (.y h) u]).length),
      List.getElem?_append_right (show (advance d k).length ≤ j by omega),
      ha,he,Nat.sub_self,ite_eq_left rfl]
    rfl
  rw [List.getElem?_append_right
    (show (advance d k ++ [Op.swap (.y h) u]).length ≤ j by omega),hp,
    (restore_at d k (j-(2*k+1))).2,ite_eq_right he]
  have hpar : (j-(2*k+1))%2 ≠ 0 ↔ j%2 = 0 := by omega
  have hlim : j-(2*k+1) < 2*k ↔ j < 4*k+1 := by omega
  simp only [hpar,hlim]

/-- The self-port case has no swap at all, including at offset zero. -/
def accessAt (h : Port) (i : Pos p r) (j : Nat) : Op :=
  match i with
  | .y v => if h = v then .nop else if j = 0 then .swap (.y h) (.y v) else .nop
  | .cell x hi => visitAt h (if hi then .hi else .lo) false x.val j
  | .tape x => visitAt h .head true x.val j

theorem access_at (h : Port) (i : Pos p r) (j : Nat) :
    ((access h i)[j]?).getD .nop = accessAt h i j := by
  cases i with
  | y v =>
    by_cases he : h = v <;> cases j <;> simp [access,accessAt,he]
  | cell x hi | tape x => exact visit_at _ _ _ _ _

theorem self_port (p r : Nat) (h : Port) (j : Nat) :
    ((chunk (.arm h (.y h) : Part p r))[j]?).getD .nop = .nop := by
  rw [chunk_at,fragment,access_at]
  simp [accessAt]

def partAt (q : Part p r) (j : Nat) : Op :=
  match q with
  | .idle => .nop
  | .arm h i => accessAt h i j
  | .center c => if j = 0 then central c else .nop

theorem part_at (q : Part p r) (j : Nat) :
    ((chunk q)[j]?).getD .nop = partAt q j := by
  rw [chunk_at]
  cases q with
  | idle => simp [fragment,partAt]
  | arm h i => exact access_at h i j
  | center g => cases j <;> simp [fragment,partAt]

/-- Only a constant-size (8-entry) plan is inspected. The upper
    three bits choose a part; the lower bits index a visit. -/
def lookup (p r : Nat) (g : Slot p r) (j : Nat) : Op :=
  match g with
  | none => .nop
  | some g =>
    match (parts p r (some g))[j / stride p]? with
    | none => .nop
    | some q => partAt q (j % stride p)

theorem slot_at (hr : r < 10*3^p) (g : Slot p r) (j : Nat) :
    ((slot p r g)[j]?).getD .nop = lookup p r g j := by
  rw [slot,uniform_at (stride_pos p) chunk (chunk_size hr)]
  cases g with
  | none =>
    cases he : (parts p r none)[j / stride p]? with
    | none => rfl
    | some q =>
      have hm := List.mem_of_getElem? he
      have hi : q = .idle := by simpa [parts,plan] using hm
      rw [hi]
      exact part_at (.idle : Part p r) (j % stride p)
  | some g =>
    simp only [lookup]
    cases he : (parts p r (some g))[j / stride p]? with
    | none => rfl
    | some q => exact part_at q _

theorem slot_hit (hr : r < 10*3^p) (g : Slot p r) (j : Nat) (hj : j < 2^(d p)) :
    (slot p r g)[j]? = some (lookup p r g j) := by
  have hh : j < (slot p r g).length := by rwa [slot_size hr]
  rw [← slot_at hr,List.getElem?_eq_getElem hh]
  rfl

theorem word_at (hr : r < 10*3^p) (w : Borrow.Word (Fin (n p r))) (j : Nat) :
    ((word p r w)[j]?).getD .nop =
      lookup p r (w[j / 2^(d p)]?) (j % 2^(d p)) := by
  rw [word,uniform_at (Nat.two_pow_pos (d p)) _ (fun g => slot_size hr (some g))]
  cases he : w[j / 2^(d p)]? with
  | none => rfl
  | some g => exact slot_at hr (some g) _

#print axioms parts_flat
#print axioms chunk_size
#print axioms slot_size
#print axioms word_size
#print axioms slot_ordinary
#print axioms word_ordinary
#print axioms slot_run
#print axioms none_run
#print axioms translation
#print axioms word_run
#print axioms word_translation
#print axioms uniform_at
#print axioms advance_at
#print axioms restore_at
#print axioms visit_at
#print axioms access_at
#print axioms self_port
#print axioms part_at
#print axioms slot_at
#print axioms slot_hit
#print axioms word_at

end ReturnFocus.AlignedRoute
