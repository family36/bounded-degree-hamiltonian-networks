prelude
import Borrow
import Suffix
import Carry

/-!
Physical increment of an arbitrary tape prefix.
There is only one tape terminal and two full-tape reflections.
Four permanent ports are used: a borrowed spare and three local gate pins.
The suffix, spare and pins may initially hold anything.
-/

namespace ReturnFocus.Prefix

abbrev Tape := Suffix.Tape
abbrev Pins := Bool × Bool × Bool

inductive Pin where
  | t | a | b

def read : Pin → Pins → Bool
  | .t, p => p.1
  | .a, p => p.2.1
  | .b, p => p.2.2

def write : Pin → Pins → Bool → Pins
  | .t, p, x => (x,p.2)
  | .a, p, x => (p.1,x,p.2.2)
  | .b, p, x => (p.1,p.2.1,x)

structure HW where
  pins : Pins
  spare : Bool
  tape : Tape

/-- Fixed alphabet. Neither the wire names nor the size of the tape
    appear as parameters of any physical operation. -/
inductive Op where
  | jZero | jOne
  | toHead (q : Pin) | toPin (q : Pin)
  | swapSpare (q : Pin)
  | neg | cx | ccx

abbrev Word := List Op

def view (q : Pin) (d : HW) : Suffix.Data := (read q d.pins,d.tape)
def plug (q : Pin) (d : HW) (e : Suffix.Data) : HW :=
  ⟨write q d.pins e.1,d.spare,e.2⟩

def act (g : Op) (d : HW) : HW :=
  match g with
  | .jZero => ⟨d.pins,d.spare,Suffix.j0 d.tape⟩
  | .jOne => ⟨d.pins,d.spare,Suffix.j1 d.tape⟩
  | .toHead q => plug q d (Suffix.act .toHead (view q d))
  | .toPin q => plug q d (Suffix.act .toPort (view q d))
  | .swapSpare q => ⟨write q d.pins d.spare,read q d.pins,d.tape⟩
  | .neg => ⟨(!d.pins.1,d.pins.2),d.spare,d.tape⟩
  | .cx => ⟨(d.pins.1 ^^ d.pins.2.1,d.pins.2),d.spare,d.tape⟩
  | .ccx => ⟨(d.pins.1 ^^ (d.pins.2.1 && d.pins.2.2),d.pins.2),d.spare,d.tape⟩

def run : Word → HW → HW
  | [], d => d
  | g::w, d => run w (act g d)

@[simp] theorem run_append (u v : Word) (d : HW) :
    run (u ++ v) d = run v (run u d) := by
  induction u generalizing d with
  | nil => rfl
  | cons g u ih => exact ih (act g d)

def lift (q : Pin) : Suffix.Gate → Op
  | .jZero => .jZero
  | .jOne => .jOne
  | .toHead => .toHead q
  | .toPort => .toPin q

theorem run_lift (q : Pin) (w : Suffix.Word) (d : HW) :
    run (w.map (lift q)) d = plug q d (Suffix.run w (view q d)) := by
  induction w generalizing d with
  | nil => cases q <;> rfl
  | cons g w ih =>
    rw [List.map_cons, run, ih, Suffix.run]
    cases q <;> cases g <;> rfl

/- Logical wires are the clock positions and one spare. -/

abbrev Wire (s : Nat) := Option (Fin s)
abbrev Memory (s : Nat) := Borrow.State (Wire s)

variable {s : Nat}

def changeBit (x : Memory s) (i : Wire s) (a : Bool) : Memory s :=
  fun j => if j = i then a else x j

@[simp] theorem change_here (x : Memory s) (i : Wire s) (a : Bool) :
    changeBit x i a i = a := by simp [changeBit]

theorem change_else {j i : Wire s} (h : j ≠ i) (x : Memory s) (a : Bool) :
    changeBit x i a j = x j := by simp [changeBit,h]

@[simp] theorem change_twice (x : Memory s) (i : Wire s) (a b : Bool) :
    changeBit (changeBit x i a) i b = changeBit x i b := by
  funext j
  by_cases h : j = i <;> simp [changeBit,h]

@[simp] theorem change_same (x : Memory s) (i : Wire s) :
    changeBit x i (x i) = x := by
  funext j
  by_cases h : j = i <;> simp [changeBit,h]

def front (x : Memory s) : Tape := List.ofFn (fun i : Fin s => x (some i))

theorem front_change (x : Memory s) (i : Fin s) (a : Bool) :
    front (changeBit x (some i) a) = (front x).set i.val a := by
  apply List.ext_getElem
  · simp [front]
  · intro j hj h'
    rw [List.getElem_set]
    have hj' : j < s := by simpa [front] using hj
    have he : (some (⟨j,hj'⟩ : Fin s)) = some i ↔ i.val = j := by
      simp only [Option.some.injEq, Fin.ext_iff]
      exact eq_comm
    simp only [front, List.getElem_ofFn, changeBit, he]

theorem access_front (x : Memory s) (tail : Tape) (i : Fin s) (a : Bool) :
    Suffix.run (Suffix.access i.val) (a,front x ++ tail) =
      (x (some i),front (changeBit x (some i) a) ++ tail) := by
  have hi : i.val < (front x).length := by simp [front]
  have at_i : (front x)[i.val] = x (some i) := by simp [front]
  have h : front x = (front x).take i.val ++ x (some i) :: (front x).drop (i.val+1) := by
    have e := List.take_append_drop i.val (front x)
    rw [List.drop_eq_getElem_cons hi, at_i] at e
    exact e.symm
  have ha := Suffix.access_eq a (x (some i)) ((front x).take i.val)
    ((front x).drop (i.val+1) ++ tail)
  rw [List.length_take_of_le (Nat.le_of_lt hi)] at ha
  rw [front_change, List.set_eq_take_append_cons_drop, ite_eq_left hi,
      List.append_assoc, List.cons_append, ← ha, ← List.cons_append, ← List.append_assoc, ← h]

def pack (x : Memory s) (p : Pins) (tail : Tape) : HW :=
  ⟨p,x none,front x ++ tail⟩

def bring (q : Pin) : Wire s → Word
  | none => [.swapSpare q]
  | some i => (Suffix.access i.val).map (lift q)

theorem bring_eq (q : Pin) (j : Wire s) (x : Memory s) (p : Pins) (tail : Tape) :
    run (bring q j) (pack x p tail) =
      pack (changeBit x j (read q p)) (write q p (x j)) tail := by
  cases j with
  | none => simp [bring,run,act,pack,front,changeBit]
  | some i =>
    rw [bring,run_lift]
    simp only [pack, view, access_front, plug, change_else (show none ≠ some i by simp)]

theorem bring_size (q : Pin) (j : Wire s) : (bring q j).length ≤ 4*s+1 := by
  cases j with
  | none => exact Nat.le_add_left _ _
  | some i =>
    rw [bring, List.length_map, Suffix.access_length]
    omega

/- Compile one legal gate, even if one of its pins is the spare wire.
   Restore the tape orientation after each individual access. -/

def route : Borrow.Gate (Wire s) → Word
  | .neg t => bring .t t ++ [.neg] ++ bring .t t
  | .cx a t => bring .t t ++ bring .a a ++ [.cx] ++ bring .a a ++ bring .t t
  | .ccx a b t => bring .t t ++ bring .a a ++ bring .b b ++ [.ccx] ++
                    bring .b b ++ bring .a a ++ bring .t t

private theorem neg_eq (x : Memory s) (p : Pins) (tail : Tape) :
    run [.neg] (pack x p tail) = pack x (!p.1,p.2) tail := rfl

private theorem cx_eq (x : Memory s) (p : Pins) (tail : Tape) :
    run [.cx] (pack x p tail) = pack x (p.1 ^^ p.2.1,p.2) tail := rfl

private theorem ccx_eq (x : Memory s) (p : Pins) (tail : Tape) :
    run [.ccx] (pack x p tail) = pack x (p.1 ^^ (p.2.1 && p.2.2),p.2) tail := rfl

private theorem change_xor (x : Memory s) (t : Wire s) (b : Bool) :
    changeBit x t (x t ^^ b) = Borrow.flip t b x := by
  funext i
  by_cases h : i = t <;> simp [changeBit,Borrow.flip,h]

theorem route_eq (g : Borrow.Gate (Wire s)) (hg : g.Valid)
    (x : Memory s) (p : Pins) (tail : Tape) :
    run (route g) (pack x p tail) = pack (g.act x) p tail := by
  cases g with
  | neg t =>
    simp only [route,run_append,bring_eq,neg_eq,read,write,change_twice,change_here,
      Borrow.Gate.act, ← change_xor, Bool.xor_true]
  | cx a t =>
    have hat : a ≠ t := hg
    simp only [route,run_append,bring_eq,cx_eq,read,write,change_twice,change_here,
      change_same, Borrow.Gate.act, ← change_xor]
    simp only [change_else hat]
  | ccx a b t =>
    change a ≠ b ∧ a ≠ t ∧ b ≠ t at hg
    obtain ⟨hab,hat,hbt⟩ := hg
    simp only [route,run_append,bring_eq,ccx_eq,read,write,change_twice,change_here,
      change_same, Borrow.Gate.act, ← change_xor]
    simp only [change_else hat, change_else hbt, change_else (Ne.symm hab)]

theorem route_size (g : Borrow.Gate (Wire s)) : (route g).length ≤ 6*(4*s+1)+1 := by
  cases g with
  | neg t =>
    have ht := bring_size .t t
    simp only [route,List.length_append,List.length_cons,List.length_nil]
    omega
  | cx a t =>
    have ht := bring_size .t t
    have ha := bring_size .a a
    simp only [route,List.length_append,List.length_cons,List.length_nil]
    omega
  | ccx a b t =>
    have ht := bring_size .t t
    have ha := bring_size .a a
    have hb := bring_size .b b
    simp only [route,List.length_append,List.length_cons,List.length_nil]
    omega

def physical (u : Borrow.Word (Wire s)) := u.flatMap route

theorem physical_eq (u : Borrow.Word (Wire s)) (h : ∀ g ∈ u, g.Valid)
    (x : Memory s) (p : Pins) (tail : Tape) :
    run (physical u) (pack x p tail) = pack (Borrow.run u x) p tail := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih =>
    have hg := h g (by simp)
    have hu : ∀ a ∈ u, a.Valid := fun a ha => h a (List.mem_cons_of_mem g ha)
    change run (route g ++ physical u) (pack x p tail) = _
    rw [run_append, route_eq g hg, ih hu]
    rfl

theorem physical_size (u : Borrow.Word (Wire s)) :
    (physical u).length ≤ u.length*(6*(4*s+1)+1) := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons g u ih =>
    have hg := route_size g
    change (route g ++ physical u).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    omega

/- Descending carry sequence, least significant wire at tape position zero. -/

def lower : (k : Nat) → k ≤ s → List (Wire s)
  | 0, _ => []
  | k+1, hk => some ⟨k,hk⟩ :: lower k (Nat.le_of_lt hk)

theorem lower_length (k : Nat) (hk : k ≤ s) : (lower k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lower, List.length_cons, ih]

theorem lower_none (k : Nat) (hk : k ≤ s) : none ∉ lower k hk := by
  induction k with
  | zero => simp [lower]
  | succ k ih => simp [lower,ih]

theorem lower_some (k : Nat) (hk : k ≤ s) (j : Fin s) :
    some j ∈ lower k hk ↔ j.val < k := by
  induction k with
  | zero => simp [lower]
  | succ k ih =>
    rw [lower, List.mem_cons, Option.some.injEq, Fin.ext_iff, ih]
    dsimp only
    omega

theorem lower_nodup (k : Nat) (hk : k ≤ s) : (lower k hk).Nodup := by
  induction k with
  | zero => simp [lower]
  | succ k ih =>
    rw [lower,List.nodup_cons,lower_some]
    exact ⟨Nat.lt_irrefl _, ih _⟩

def controls (i : Fin s) : List (Wire s) := lower i.val (Nat.le_of_lt i.isLt)
def gate (i : Fin s) := Borrow.compile (controls i) (some i) none

theorem gate_nodup (i : Fin s) : (some i :: none :: controls i).Nodup := by
  simp [controls,List.nodup_cons,lower_none,lower_some,lower_nodup]

def mem (x : ClockCycle.State s) (q : Bool) : Memory s
  | none => q
  | some i => x i

theorem controls_eq (i : Fin s) (x : ClockCycle.State s) (q : Bool) :
    (controls i).all (mem x q) = Carry.below i x := by
  rw [Bool.eq_iff_iff, List.all_eq_true, Carry.below_iff]
  constructor
  · intro h j hj
    exact h (some j) ((lower_some _ _ _).mpr hj)
  · intro h j hj
    cases j with
    | none => exact False.elim (lower_none _ _ hj)
    | some j => exact h j ((lower_some _ _ _).mp hj)

theorem gate_eq (i : Fin s) (x : ClockCycle.State s) (q : Bool) :
    Borrow.run (gate i) (mem x q) = mem (Carry.flip i x) q := by
  funext j
  rw [gate, Borrow.compile_eq _ _ _ (gate_nodup i), controls_eq]
  cases j with
  | none => rfl
  | some j =>
    by_cases h : j = i
    · subst j
      simp only [mem, Carry.flip, ↓reduceIte]
      cases Carry.below i x <;> simp [Ring.bitXor]
    · simp [mem, Carry.flip,h]

theorem gate_size (i : Fin s) : (gate i).length ≤ 4*s^2 := by
  apply Borrow.compile_quad
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  · rw [controls, lower_length]
    omega

def descend : (k : Nat) → k ≤ s → Borrow.Word (Wire s)
  | 0, _ => []
  | k+1, hk => gate ⟨k,hk⟩ ++ descend k (Nat.le_of_lt hk)

theorem descend_valid (k : Nat) (hk : k ≤ s) : ∀ g ∈ descend k hk, g.Valid := by
  induction k with
  | zero => simp [descend]
  | succ k ih =>
    intro g hg
    rw [descend,List.mem_append] at hg
    rcases hg with h | h
    · exact Borrow.compile_valid _ _ _ (gate_nodup ⟨k,hk⟩) _ h
    · exact ih _ _ h

theorem descend_eq (k : Nat) (hk : k ≤ s) (x : ClockCycle.State s) (q : Bool) :
    Borrow.run (descend k hk) (mem x q) = mem (Carry.descend k hk x) q := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [descend, Borrow.run_append, gate_eq, ih, Carry.descend]

theorem descend_size (k : Nat) (hk : k ≤ s) :
    (descend k hk).length ≤ k*(4*s^2) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := gate_size (s:=s) ⟨k,hk⟩
    have h' := ih (Nat.le_of_lt hk)
    rw [descend, List.length_append, Nat.succ_mul]
    omega

/-- The emitted physical word depends only on the length of the clock.
    It does not inspect the length or contents of the suffix. -/
def increment (s : Nat) : Word := physical (descend s (Nat.le_refl s))

theorem increment_eq (x : ClockCycle.State s) (p : Pins) (q : Bool) (tail : Tape) :
    run (increment s) ⟨p,q,List.ofFn x ++ tail⟩ =
      ⟨p,q,List.ofFn (ClockCycle.increment s x) ++ tail⟩ := by
  change run (physical (descend s (Nat.le_refl s))) (pack (mem x q) p tail) =
    pack (mem (ClockCycle.increment s x) q) p tail
  rw [physical_eq _ (descend_valid _ _), descend_eq, Carry.descending_increment]

theorem increment_fin {b : Nat} (x : ClockCycle.State s) (y : ClockCycle.State b)
    (p : Pins) (q : Bool) :
    run (increment s) ⟨p,q,List.ofFn (Suffix.join x y)⟩ =
      ⟨p,q,List.ofFn (Suffix.join (ClockCycle.increment s x) y)⟩ := by
  rw [Suffix.join_ofFn, Suffix.join_ofFn, increment_eq]

theorem increment_size (s : Nat) : (increment s).length ≤ 2^7*s^4 := by
  by_cases hs : 0 < s
  · calc
      (increment s).length ≤ (descend s (Nat.le_refl s)).length*(6*(4*s+1)+1) :=
        physical_size _
      _ ≤ (s*(4*s^2))*(32*s) :=
        Nat.mul_le_mul (descend_size _ _) (by omega)
      _ = 2^7*s^4 := by
        rw [show (2:Nat)^7 = 4*32 by decide]
        simp only [Nat.pow_succ, Nat.pow_zero]
        ac_rfl
  · have : s = 0 := by omega
    subst s
    exact Nat.zero_le _

theorem certified (s : Nat) :
    ∃ w : Word, w.length ≤ 2^7*s^4 ∧
      ∀ (x : ClockCycle.State s) (p : Pins) (q : Bool) (tail : Tape),
        run w ⟨p,q,List.ofFn x ++ tail⟩ =
          ⟨p,q,List.ofFn (ClockCycle.increment s x) ++ tail⟩ :=
  ⟨increment s,increment_size s,increment_eq⟩

/-- Explicit common alphabet, independent of both lengths. -/
def letters : Word :=
  [.jZero,.jOne,.toHead .t,.toHead .a,.toHead .b,.toPin .t,.toPin .a,.toPin .b,
    .swapSpare .t,.swapSpare .a,.swapSpare .b,.neg,.cx,.ccx]

theorem letters_length : letters.length = 14 := rfl

theorem letters_cover (g : Op) : g ∈ letters := by
  cases g with
  | toHead q | toPin q | swapSpare q => cases q <;> simp [letters]
  | _ => simp [letters]

theorem act_twice (g : Op) (d : HW) : act g (act g d) = d := by
  rcases d with ⟨⟨t,a,b⟩,q,tail⟩
  cases g with
  | jZero =>
    have h : Suffix.j0 (Suffix.j0 tail) = tail := Suffix.reflect_twice false tail
    simp [act,h]
  | jOne =>
    have h : Suffix.j1 (Suffix.j1 tail) = tail := Suffix.reflect_twice true tail
    simp [act,h]
  | toHead i | toPin i =>
    cases i <;> cases tail <;> simp [act,plug,view,read,write,Suffix.act]
  | swapSpare i => cases i <;> rfl
  | neg | cx | ccx => simp [act]

#print axioms letters_cover
#print axioms act_twice
#print axioms run_lift
#print axioms access_front
#print axioms bring_eq
#print axioms route_eq
#print axioms physical_eq
#print axioms physical_size
#print axioms gate_eq
#print axioms descend_valid
#print axioms descend_eq
#print axioms descend_size
#print axioms increment_eq
#print axioms increment_fin
#print axioms increment_size
#print axioms certified

end ReturnFocus.Prefix
