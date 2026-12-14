import Sweep
import Guard

/-!
Two fixed colors, two reflections. A word over these concrete physical
letters realizes one prescribed cycle in parallel on one residue class.
The alphabet and the word are independent of the ambient ring exponent p.
-/

namespace ReturnFocus.ClassGate

open ReturnFocus.Sweep
open ReturnFocus.Ring
open ReturnFocus.Wiring (period Color Lead)

variable {a b p r : Nat}

abbrev Sym := Option T
abbrev Triple := Sym × Sym × Sym

local instance : DecidableEq T := by
  intro x y
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

def swap (x y t : Triple) : Triple := if t = x then y else if t = y then x else t

def three (x y z t : Triple) : Triple :=
  if t = x then y else if t = y then z else if t = z then x else t

theorem swap_twice (x y t : Triple) : swap x y (swap x y t) = t := by
  by_cases h : x = y
  · subst y
    by_cases h : t = x <;> simp [swap,h]
  by_cases hx : t = x
  · simp [swap,hx,Ne.symm h]
  by_cases hy : t = y <;> simp [swap,hx,hy]

/-- Chronological order: (xy), (yz), (xy), (yz). -/
theorem swap_comm (x y z t : Triple) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    swap y z (swap x y (swap y z (swap x y t))) = three x y z t := by
  by_cases hx : t = x
  · simp [swap,three,hx,Ne.symm hxz,Ne.symm hyz]
  by_cases hy : t = y
  · simp [swap,three,hy,hxy,hxz,Ne.symm hxy]
  by_cases hz : t = z
  · simp [swap,three,hz,hxy,hxz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz]
  · simp [swap,three,hx,hy,hz]

def triple (u : Data p) (i : Site p) : Triple :=
  (u i,u (shift i 1),u (shift i 2))

def part (t : Triple) : Nat → Sym
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

theorem part_triple (u : Data p) (i : Site p) {d : Nat} (hd : d < 3) :
    part (triple u i) d = u (shift i d) := by
  rcases d with _|_|_|d
  · rw [shift_zero]; rfl
  · rfl
  · rfl
  · omega

theorem width_dvd (hp : 0 < p) : 3 ∣ 3^p := by
  exact Nat.pow_dvd_pow 3 (show 1 ≤ p from hp)

theorem width_lb (hp : 0 < p) : 3 ≤ 3^p := by
  change 3^1 ≤ 3^p
  exact Nat.pow_le_pow_right (by decide) hp

theorem shift_mod3 (hp : 0 < p) (i : Site p) (d : Nat) :
    (shift i d).val % 3 = (i.val % 3 + d) % 3 := by
  simp only [shift,Nat.mod_mod_of_dvd _ (width_dvd hp),Nat.mod_add_mod]

/-- The triples on one fixed alignment partition the *whole* cyclic ring,
    including a triple that might straddle index 0. -/
theorem aligned_cover (hp : 0 < p) (b : Nat) (k : Site p) :
    ∃ (i : Site p) (d : Nat), i.val % 3 = b % 3 ∧ d < 3 ∧ shift i d = k := by
  let d := gap 3 (k.val%3) (b%3)
  have hd : d < 3 := (gap_spec (Nat.mod_lt k.val (by decide : 0 < 3))
    (Nat.mod_lt b (by decide : 0 < 3))).1
  have he : (b%3 + d)%3 = k.val%3 :=
    (gap_spec (Nat.mod_lt k.val (by decide : 0 < 3))
      (Nat.mod_lt b (by decide : 0 < 3))).2
  let i := shift k (3^p-d)
  have h : shift i d = k := by
    have := width_lb hp
    unfold i
    rw [shift_add,show 3^p-d+d = 3^p by omega,shift_wrap]
  refine ⟨i,d,?_,hd,h⟩
  have h' := shift_mod3 hp i d
  rw [h] at h'
  rw [Nat.add_comm] at he h'
  exact (gap_unique hd (Nat.mod_lt _ (by decide)) h'.symm).symm.trans
    (gap_unique hd (Nat.mod_lt _ (by decide)) he)

theorem aligned_unique (hp : 0 < p) {i j : Site p} {d e : Nat}
    (hi : i.val%3 = j.val%3) (hd : d < 3) (he : e < 3) (h : shift i d = shift j e) :
    i = j ∧ d = e := by
  have hm := shift_mod3 hp i d
  rw [h,shift_mod3 hp,hi] at hm
  have ht : j.val % 3 < 3 := Nat.mod_lt _ (by decide)
  have hd' := gap_unique ht hd hm.symm
  have he' := gap_unique ht he (rfl : (j.val%3+e)%3 = _)
  have eq : d = e := hd'.symm.trans he'
  subst e
  have hw := width_lb hp
  have hh := congrArg (fun z : Site p => shift z (3^p-d)) h
  simp only [shift_add,show d+(3^p-d) = 3^p by omega,shift_wrap] at hh
  exact ⟨hh,rfl⟩

/-- Semantics on all triples of alignment b, not just the selected ones. -/
def Parallel (a b : Nat) (f : Triple → Triple) (u v : Data p) : Prop :=
  ∀ i : Site p, i.val%3 = b%3 → triple v i =
    if phase a i = b then f (triple u i) else triple u i

theorem period_dvd (a : Nat) : 3 ∣ period a := width_dvd (by omega : 0 < 2*a+5)

theorem phase_align {i : Site p} (hi : phase a i = b) : i.val % 3 = b % 3 := by
  rw [← hi]
  exact (Nat.mod_mod_of_dvd _ (period_dvd a)).symm

theorem selected {u v : Data p} {f : Triple → Triple} (h : Parallel a b f u v)
    (i : Site p) (hi : phase a i = b) : triple v i = f (triple u i) := by
  rw [h i (phase_align hi),ite_eq_left hi]

theorem outside (hp : 0 < p) {u v : Data p} {f : Triple → Triple}
    (h : Parallel a b f u v) (k : Site p)
    (hk : ∀ i : Site p, phase a i = b → ∀ d < 3, shift i d ≠ k) :
    v k = u k := by
  obtain ⟨i,d,hi,hd,he⟩ := aligned_cover hp b k
  have hn : phase a i ≠ b := fun hm => hk i hm d hd he
  rw [← he,← part_triple v i hd,← part_triple u i hd,h i hi,ite_eq_right hn]

theorem parallel_comp {u v w : Data p} {f g : Triple → Triple}
    (h : Parallel a b f u v) (k : Parallel a b g v w) :
    Parallel a b (fun t => g (f t)) u w := by
  intro i hi
  rw [k i hi,h i hi]
  split <;> rfl

/-! The static colors are computed from the site number alone. -/
def dye (r : Nat) (i : Site p) : Bool :=
  (List.range p).any fun h => decide (0 < h ∧ i.val % (3 * 3^h) = r * 3^h)

theorem dye_iff (i : Site p) (hr : 0 < r) (hr' : r < 3) :
    dye r i = true ↔ Color i.val r := by
  simp only [dye,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨h,_,hh,he⟩
    refine ⟨h,hh,i.val/(3*3^h),?_⟩
    have e := Nat.mod_add_div i.val (3*3^h)
    rw [he] at e
    exact e.symm.trans (by rw [Nat.mul_add]; ac_rfl)
  · rintro ⟨h,hh,k,he⟩
    have hl : 3^h ≤ i.val := by
      rw [he]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hu : h < p := by
      apply Classical.byContradiction
      intro h'
      have hm := Nat.pow_le_pow_right (by decide : 0 < 3) (show p ≤ h by omega)
      omega
    refine ⟨h,hu,hh,?_⟩
    have hl' : r * 3^h < 3 * 3^h :=
      Nat.mul_lt_mul_of_pos_right hr' (Nat.pow_pos (by decide))
    rw [he,show 3^h*(r+3*k) = r*3^h+(3*3^h)*k by grind,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl']

theorem colored_aligned {i : Site p} (h : Color i.val r) : i.val%3 = 0 := by
  obtain ⟨e,he,k,hk⟩ := h
  rw [hk]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (width_dvd he) _)

def tileBase (i : Site p) : Site p :=
  ⟨i.val - i.val%3,Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem tileBase_eq (hp : 0 < p) (i : Site p)
    (hi : i.val%3 = 0) {d : Nat} (hd : d < 3) :
    tileBase (shift i d) = i ∧ (shift i d).val%3 = d := by
  have hm := Nat.mod_eq_zero_of_dvd (width_dvd hp)
  have hu : i.val + d < 3^p := by omega
  have he : (shift i d).val = i.val+d := Nat.mod_eq_of_lt hu
  have he' : (shift i d).val%3 = d := by rw [he]; omega
  refine ⟨?_, he'⟩
  apply Fin.ext
  simp only [tileBase,he]
  omega

def paint (r : Nat) (x y : Triple) (u : Data p) : Data p := fun k =>
  let i := tileBase k
  let t := triple u i
  part (if dye r i then swap x y t else t) (k.val%3)

/-- The three outputs at each aligned site see its own input triple. -/
theorem paint_read (hp : 0 < p) (i : Site p) (hi : i.val%3 = 0)
    (x y : Triple) (u : Data p) :
    triple (paint r x y u) i =
      if dye r i then swap x y (triple u i) else triple u i := by
  have h (d : Nat) (hd : d < 3) : paint r x y u (shift i d) =
      part (if dye r i then swap x y (triple u i) else triple u i) d := by
    obtain ⟨ht,he⟩ := tileBase_eq hp i hi hd
    simp only [paint,ht,he]
  have h0 := h 0 (by decide)
  rw [shift_zero] at h0
  change (paint r x y u i,paint r x y u (shift i 1),paint r x y u (shift i 2)) = _
  rw [h0,h 1 (by decide),h 2 (by decide)]
  rfl

theorem paint_twice (hp : 0 < p) (r : Nat) (x y : Triple) (u : Data p) :
    paint r x y (paint r x y u) = u := by
  funext k
  obtain ⟨i,d,hi,hd,h⟩ := aligned_cover hp 0 k
  have ht : triple (paint r x y (paint r x y u)) i = triple u i := by
    rw [paint_read hp i hi,paint_read hp i hi]
    cases dye r i <;> simp [swap_twice]
  rw [← h,← part_triple (paint r x y (paint r x y u)) i hd,← part_triple u i hd,ht]

/-! Two reflections generate either unit shift. -/
def mirror0 (i : Site p) : Site p :=
  ⟨(3^p-i.val)%3^p,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def mirror1 (i : Site p) := shift (mirror0 i) 1

@[simp] theorem mirror0_twice (i : Site p) : mirror0 (mirror0 i) = i := by
  apply Fin.ext
  simp only [mirror0]
  by_cases h : i.val = 0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (show 3^p - i.val < 3^p by omega),
      show 3^p-(3^p-i.val) = i.val by omega,Nat.mod_eq_of_lt i.isLt]

theorem mirror_shift (i : Site p) :
    shift (mirror0 (shift i 1)) 1 = mirror0 i := by
  apply Fin.ext
  simp only [mirror0,shift,Nat.mod_add_mod]
  by_cases h : i.val+1 < 3^p
  · rw [Nat.mod_eq_of_lt h,show 3^p-(i.val+1)+1 = 3^p-i.val by omega]
  · rw [show i.val+1 = 3^p by omega,Nat.mod_self,Nat.sub_zero,
      Nat.add_mod_left,show 3^p-i.val = 1 by omega]

@[simp] theorem mirror1_twice (i : Site p) : mirror1 (mirror1 i) = i := by
  unfold mirror1
  rw [mirror_shift,mirror0_twice]

/-- The alphabet has two reflection letters and ordered pairs of triple
    symbols for each color. No address or clock is a letter parameter. -/
inductive Letter where
  | reflect0 | reflect1
  | first (x y : Triple)
  | second (x y : Triple)

def exec : Letter → Data p → Data p
  | .reflect0, u => fun i => u (mirror0 i)
  | .reflect1, u => fun i => u (mirror1 i)
  | .first x y, u => paint 1 x y u
  | .second x y, u => paint 2 x y u

theorem involution (hp : 0 < p) (g : Letter) (u : Data p) : exec g (exec g u) = u := by
  cases g with
  | reflect0 => funext i; simp [exec]
  | reflect1 => funext i; simp [exec]
  | first x y => exact paint_twice hp _ _ _ _
  | second x y => exact paint_twice hp _ _ _ _

abbrev Word := List Letter

def run : Word → Data p → Data p
  | [], u => u
  | g::gs, u => run gs (exec g u)

theorem run_append (w w' : Word) (u : Data p) :
    run (w ++ w') u = run w' (run w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append,run,ih]

def left : Nat → Word
  | 0 => []
  | n+1 => left n ++ [.reflect1,.reflect0]

def right : Nat → Word
  | 0 => []
  | n+1 => .reflect0 :: .reflect1 :: right n

theorem left_length (d : Nat) : (left d).length = 2*d := by
  induction d <;> simp_all [left,Nat.mul_succ]

theorem right_length (d : Nat) : (right d).length = 2*d := by
  induction d <;> simp_all [right,Nat.mul_succ]

theorem run_left (d : Nat) (u : Data p) (i : Site p) :
    run (left d) u i = u (shift i d) := by
  induction d generalizing i with
  | zero => rw [shift_zero]; rfl
  | succ d ih =>
    rw [left,run_append]
    simp only [run,exec,mirror1,mirror0_twice,ih,shift_add,Nat.add_comm 1 d]

theorem undo_right (d : Nat) (u : Data p) : run (left d) (run (right d) u) = u := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [left,right,run_append]
    funext i
    simp only [run,ih,exec,mirror0_twice,mirror1_twice]

theorem triple_left (d : Nat) (u : Data p) (i : Site p) :
    triple (run (left d) u) i = triple u (shift i d) := by
  simp only [triple,run_left,shift_add,Nat.add_comm 1 d,Nat.add_comm 2 d]

theorem triple_right (d : Nat) (u : Data p) (i : Site p) :
    triple (run (right d) u) (shift i d) = triple u i := by
  rw [← triple_left,undo_right]

/-! The color commutator, followed by translation to any residue. -/

def q (a : Nat) := 3^(2*a+4)
def delta (a b : Nat) := gap (period a) (q a) b

theorem period_q (a : Nat) : period a = 3*q a := by
  unfold period q
  rw [show 2*a+5 = (2*a+4)+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem q_lt (a : Nat) : q a < period a := by
  have h : 0 < q a := Nat.pow_pos (by decide)
  rw [period_q]
  omega

theorem q_mod3 (a : Nat) : q a % 3 = 0 :=
  Nat.mod_eq_zero_of_dvd (width_dvd (show 0 < 2*a+4 by omega))

theorem delta_lt (hb : b < period a) : delta a b < period a :=
  (gap_spec (q_lt a) hb).1

theorem delta_align (hp : 0 < p) (hb : b < period a) (i : Site p)
    (hi : i.val % 3 = b % 3) : (shift i (delta a b)).val % 3 = 0 := by
  have he : (b + delta a b) % period a = q a := (gap_spec (q_lt a) hb).2
  rw [shift_mod3 hp,hi,Nat.mod_add_mod,
    ← Nat.mod_mod_of_dvd _ (period_dvd a),he,q_mod3]

theorem delta_class (hp : 2*a+5 ≤ p) (hb : b < period a) (i : Site p) :
    phase a (shift i (delta a b)) = q a ↔ phase a i = b := by
  rw [phase_shift hp]
  have he : (b + delta a b) % period a = q a := (gap_spec (q_lt a) hb).2
  constructor
  · intro h
    rw [Nat.add_comm] at h he
    exact (gap_unique (delta_lt hb) (phase_lt _ _) h).symm.trans
      (gap_unique (delta_lt hb) hb he)
  · intro h
    rw [h,he]

theorem color_intersection (hp : 2*a+5 ≤ p) (i : Site p) :
    dye 1 i = true ∧ dye 2 (shift i (q a)) = true ↔ phase a i = q a := by
  rw [dye_iff _ (by decide) (by decide),dye_iff _ (by decide) (by decide)]
  unfold phase
  rw [period_q]
  exact Wiring.selector i.isLt (show 0 < 2*a+4 by omega) (by omega)

/-- Transport the right color back by q.  The shift preserves triple
    alignment, which rules out all partial overlaps. -/
def firstWord (x y : Triple) : Word := [.first x y]
def secondWord (a : Nat) (y z : Triple) : Word :=
  right (q a) ++ [.second y z] ++ left (q a)

theorem run_first (hp : 0 < p) (i : Site p) (hi : i.val%3 = 0)
    (x y : Triple) (u : Data p) :
    triple (run (firstWord x y) u) i =
      if dye 1 i then swap x y (triple u i) else triple u i :=
  paint_read hp i hi x y u

theorem run_second (hp : 0 < p) (i : Site p) (hi : i.val%3 = 0)
    (y z : Triple) (u : Data p) :
    triple (run (secondWord a y z) u) i =
      if dye 2 (shift i (q a)) then swap y z (triple u i) else triple u i := by
  have hq : (shift i (q a)).val%3 = 0 := by rw [shift_mod3 hp,hi,Nat.zero_add,q_mod3]
  rw [secondWord,run_append,run_append,triple_left,run,run,exec,
      paint_read hp _ hq,triple_right]

def commWord (a : Nat) (x y z : Triple) : Word :=
  firstWord x y ++ secondWord a y z ++ firstWord x y ++ secondWord a y z

theorem comm_at_q (hp : 2*a+5 ≤ p) (x y z : Triple)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (u : Data p)
    (i : Site p) (hi : i.val%3 = 0) :
    triple (run (commWord a x y z) u) i =
      if phase a i = q a then three x y z (triple u i) else triple u i := by
  have hp' : 0 < p := by omega
  have hc := color_intersection hp i
  simp only [commWord,run_append,run_second hp' i hi,run_first hp' i hi]
  cases he : dye 1 i <;> cases hf : dye 2 (shift i (q a)) <;>
    simp [he,hf] at hc <;> simp [hc,swap_twice,swap_comm _ _ _ _ hxy hxz hyz]

def cycleWord (a b : Nat) (x y z : Triple) : Word :=
  right (delta a b) ++ commWord a x y z ++ left (delta a b)

theorem cycle_semantics (hp : 2*a+5 ≤ p) (hb : b < period a)
    (x y z : Triple) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (u : Data p) :
    Parallel a b (three x y z) u (run (cycleWord a b x y z) u) := by
  intro i hi
  have ha := delta_align (by omega : 0 < p) hb i hi
  rw [cycleWord,run_append,run_append,triple_left,
      comm_at_q hp x y z hxy hxz hyz _ _ ha,triple_right]
  simp only [delta_class hp hb]

theorem cycle_length (a b : Nat) (x y z : Triple) :
    (cycleWord a b x y z).length = 4*delta a b + 8*q a + 4 := by
  simp only [cycleWord,commWord,firstWord,secondWord,List.length_append,
    List.length_cons,List.length_nil,left_length,right_length]
  omega

theorem cycle_bound (hb : b < period a) (x y z : Triple) :
    (cycleWord a b x y z).length ≤ 7*period a := by
  have hd := delta_lt hb
  have he := period_q a
  rw [cycle_length]
  omega

/-- A concrete word, chosen *before* the ring size and the input data,
    with exact behavior both on the selected triples and off their union. -/
theorem class_cycle (hb : b < period a) (x y z : Triple)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ w : Word, w.length ≤ 7*period a ∧
      ∀ p, 2*a+5 ≤ p → ∀ u : Data p,
        (∀ i : Site p, phase a i = b → triple (run w u) i = three x y z (triple u i)) ∧
        (∀ k : Site p, (∀ i : Site p, phase a i = b → ∀ d < 3, shift i d ≠ k) →
          run w u k = u k) := by
  refine ⟨cycleWord a b x y z,cycle_bound hb x y z,?_⟩
  intro p hp u
  have h := cycle_semantics hp hb x y z hxy hxz hyz u
  exact ⟨selected h,outside (by omega) h⟩

/-! Direct bridge to the finite permutations in Guard. -/

abbrev Frame := Guard.Frame Triple

theorem named (f : Frame) (i j : Guard.P) : f.pt i = f.pt j ↔ i = j := by
  constructor
  · intro he
    have h := congrArg f.tag he
    rw [f.decode,f.decode] at h
    exact Option.some.inj h
  · intro he
    rw [he]

theorem unnamed (f : Frame) (t : Triple) (ht : f.tag t = none) (i : Guard.P) :
    t ≠ f.pt i := by
  intro he
  rw [he,f.decode] at ht
  contradiction

theorem frame_three (f : Frame) (t : Triple) :
    three (f.pt .a) (f.pt .b) (f.pt .e) t = Guard.cycle3 f t := by
  cases ht : f.tag t with
  | none => simp [three,Guard.cycle3,ht,unnamed f t ht]
  | some i =>
    rw [← f.encode t i ht]
    cases i <;> simp [three,named,Guard.cycle3,f.decode,Guard.tri]

theorem cycle_frame_semantics (hp : 2*a+5 ≤ p) (hb : b < period a) (f : Frame) (u : Data p) :
    Parallel a b (Guard.cycle3 f) u
      (run (cycleWord a b (f.pt .a) (f.pt .b) (f.pt .e)) u) := by
  rw [← funext (frame_three f)]
  exact cycle_semantics hp hb _ _ _ (by simp [named]) (by simp [named]) (by simp [named]) u

/-- Chronological (a c d), (a c b) gives (a b)(c d). -/
theorem double_eq (f : Frame) (t : Triple) :
    three (f.pt .a) (f.pt .c) (f.pt .b)
      (three (f.pt .a) (f.pt .c) (f.pt .d) t) = Guard.act f t := by
  cases ht : f.tag t with
  | none => simp [three,Guard.act,ht,unnamed f t ht]
  | some i =>
    rw [← f.encode t i ht]
    cases i <;> simp [three,named,Guard.act,f.decode,Guard.D]

def doubleWord (a b : Nat) (f : Frame) : Word :=
  cycleWord a b (f.pt .a) (f.pt .c) (f.pt .d) ++
  cycleWord a b (f.pt .a) (f.pt .c) (f.pt .b)

theorem double_semantics (hp : 2*a+5 ≤ p) (hb : b < period a) (f : Frame) (u : Data p) :
    Parallel a b (Guard.act f) u (run (doubleWord a b f) u) := by
  rw [doubleWord,run_append,← funext (double_eq f)]
  apply parallel_comp
  · exact cycle_semantics hp hb _ _ _ (by simp [named]) (by simp [named]) (by simp [named]) u
  · exact cycle_semantics hp hb _ _ _ (by simp [named]) (by simp [named]) (by simp [named]) _

theorem double_bound (hb : b < period a) (f : Frame) :
    (doubleWord a b f).length ≤ 14*period a := by
  rw [doubleWord,List.length_append]
  have h := cycle_bound hb (f.pt .a) (f.pt .c) (f.pt .d)
  have h' := cycle_bound hb (f.pt .a) (f.pt .c) (f.pt .b)
  omega

def productWord (a b : Nat) : List Frame → Word
  | [] => []
  | f::fs => doubleWord a b f ++ productWord a b fs

theorem product_semantics (hp : 2*a+5 ≤ p) (hb : b < period a)
    (fs : List Frame) (u : Data p) :
    Parallel a b (Guard.product fs) u (run (productWord a b fs) u) := by
  induction fs generalizing u with
  | nil =>
    intro i hi
    simp [productWord,Guard.product,run]
  | cons f fs ih =>
    rw [productWord,run_append]
    exact parallel_comp (f:=Guard.act f) (g:=Guard.product fs)
      (double_semantics hp hb f u) (ih _)

theorem product_bound (hb : b < period a) (fs : List Frame) :
    (productWord a b fs).length ≤ fs.length * (14*period a) := by
  induction fs with
  | nil => simp [productWord]
  | cons f fs ih =>
    rw [productWord,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (double_bound hb f)

/-! Physical implementation of all three point letters of Sweep.
    For fixed middle symbol and two choices of the last symbol, exchange
    two possible first symbols simultaneously by a double transposition. -/

def exchange (x y t : Sym) := if t = x then y else if t = y then x else t

def unary (f : Sym → Sym) (t : Triple) : Triple := (f t.1,t.2)

def pairGate (x y m l h : Sym) (t : Triple) : Triple :=
  if t.2.1 = m ∧ (t.2.2 = l ∨ t.2.2 = h) then unary (exchange x y) t else t

def pairWord (a b : Nat) (x y m l h : Sym) : Word :=
  cycleWord a b (x,m,l) (x,m,h) (y,m,h) ++
  cycleWord a b (x,m,l) (x,m,h) (y,m,l)

theorem pair_gate_eq {x y l h : Sym} (hxy : x ≠ y) (hl : l ≠ h) (m : Sym) (t : Triple) :
    three (x,m,l) (x,m,h) (y,m,l) (three (x,m,l) (x,m,h) (y,m,h) t) =
      pairGate x y m l h t := by
  rcases t with ⟨u,j,k⟩
  simp only [three,pairGate,unary,exchange,Prod.mk.injEq]
  grind

theorem pair_semantics (hp : 2*a+5 ≤ p) (hb : b < period a)
    {x y l h : Sym} (hxy : x ≠ y) (hl : l ≠ h) (m : Sym) (u : Data p) :
    Parallel a b (pairGate x y m l h) u (run (pairWord a b x y m l h) u) := by
  rw [pairWord,run_append,← funext (pair_gate_eq hxy hl m)]
  apply parallel_comp
  · exact cycle_semantics hp hb _ _ _ (by simp [hl]) (by simp [hxy]) (by simp [hxy]) u
  · exact cycle_semantics hp hb _ _ _ (by simp [hl]) (by simp [hxy]) (by simp [hxy]) _

theorem pair_bound (hb : b < period a) (x y m l h : Sym) :
    (pairWord a b x y m l h).length ≤ 14*period a := by
  rw [pairWord,List.length_append]
  have h₁ := cycle_bound hb (x,m,l) (x,m,h) (y,m,h)
  have h₂ := cycle_bound hb (x,m,l) (x,m,h) (y,m,l)
  omega

def fibre (x y m : Sym) (t : Triple) : Triple :=
  if t.2.1 = m then unary (exchange x y) t else t

def fibreWord (a b : Nat) (x y m : Sym) : Word :=
  pairWord a b x y m none (some .z) ++
  pairWord a b x y m (some .p) (some .n)

theorem fibre_eq (x y m : Sym) (t : Triple) :
    pairGate x y m (some .p) (some .n) (pairGate x y m none (some .z) t) =
      fibre x y m t := by
  rcases t with ⟨u,j,_|k⟩
  · by_cases he : j = m <;> simp [pairGate,fibre,unary,he]
  · cases k <;> by_cases he : j = m <;> simp [pairGate,fibre,unary,he]

theorem fibre_semantics (hp : 2*a+5 ≤ p) (hb : b < period a)
    {x y : Sym} (hxy : x ≠ y) (m : Sym) (u : Data p) :
    Parallel a b (fibre x y m) u (run (fibreWord a b x y m) u) := by
  rw [fibreWord,run_append,← funext (fibre_eq x y m)]
  apply parallel_comp
  · exact pair_semantics hp hb hxy (by decide) m u
  · exact pair_semantics hp hb hxy (by decide) m _

theorem fibre_bound (hb : b < period a) (x y m : Sym) :
    (fibreWord a b x y m).length ≤ 28*period a := by
  rw [fibreWord,List.length_append]
  have h₁ := pair_bound hb x y m none (some .z)
  have h₂ := pair_bound hb x y m (some .p) (some .n)
  omega

def unaryWord (a b : Nat) (x y : Sym) : Word :=
  fibreWord a b x y none ++ fibreWord a b x y (some .z) ++
  fibreWord a b x y (some .p) ++ fibreWord a b x y (some .n)

theorem unary_eq (x y : Sym) (t : Triple) :
    fibre x y (some .n) (fibre x y (some .p)
      (fibre x y (some .z) (fibre x y none t))) = unary (exchange x y) t := by
  rcases t with ⟨u,_|j,k⟩
  · rfl
  · cases j <;> rfl

theorem unary_semantics (hp : 2*a+5 ≤ p) (hb : b < period a)
    {x y : Sym} (hxy : x ≠ y) (u : Data p) :
    Parallel a b (unary (exchange x y)) u (run (unaryWord a b x y) u) := by
  rw [unaryWord,run_append,run_append,run_append,← funext (unary_eq x y)]
  apply parallel_comp
  · apply parallel_comp
    · apply parallel_comp
      · exact fibre_semantics hp hb hxy none u
      · exact fibre_semantics hp hb hxy (some .z) _
    · exact fibre_semantics hp hb hxy (some .p) _
  · exact fibre_semantics hp hb hxy (some .n) _

theorem unary_bound (hb : b < period a) (x y : Sym) :
    (unaryWord a b x y).length ≤ 112*period a := by
  rw [unaryWord,List.length_append,List.length_append,List.length_append]
  have h₁ := fibre_bound hb x y none
  have h₂ := fibre_bound hb x y (some .z)
  have h₃ := fibre_bound hb x y (some .p)
  have h₄ := fibre_bound hb x y (some .n)
  omega

def pointWord (a b : Nat) : Local → Word
  | .swap => unaryWord a b (some .z) (some .p)
  | .cnot => unaryWord a b (some .z) (some .n)
  | .flipHi => unaryWord a b none (some .p) ++ unaryWord a b (some .z) (some .n)

theorem swap_eq : perm .swap = exchange (some .z) (some .p) := by
  funext t
  rcases t with _|v
  · rfl
  · cases v <;> rfl

theorem cnot_eq : perm .cnot = exchange (some .z) (some .n) := by
  funext t
  rcases t with _|v
  · rfl
  · cases v <;> rfl

theorem flip_eq (t : Triple) :
    unary (exchange (some .z) (some .n)) (unary (exchange none (some .p)) t) =
      unary (perm .flipHi) t := by
  rcases t with ⟨_|v,k⟩
  · rfl
  · cases v <;> rfl

theorem point_semantics (hp : 2*a+5 ≤ p) (hb : b < period a) (l : Local) (u : Data p) :
    Parallel a b (unary (perm l)) u (run (pointWord a b l) u) := by
  cases l with
  | swap =>
    rw [pointWord,swap_eq]
    exact unary_semantics hp hb (by decide) u
  | cnot =>
    rw [pointWord,cnot_eq]
    exact unary_semantics hp hb (by decide) u
  | flipHi =>
    rw [pointWord,run_append,← funext flip_eq]
    apply parallel_comp
    · exact unary_semantics hp hb (by decide) u
    · exact unary_semantics hp hb (by decide) _

theorem point_bound (hb : b < period a) (l : Local) :
    (pointWord a b l).length ≤ 224*period a := by
  have h₁ := unary_bound hb (some .z) (some .p)
  have h₂ := unary_bound hb (some .z) (some .n)
  have h₃ := unary_bound hb none (some .p)
  cases l <;> simp only [pointWord,List.length_append] <;> omega

theorem parallel_ext (hp : 0 < p) {u v v' : Data p} {f : Triple → Triple}
    (h : Parallel a b f u v) (h' : Parallel a b f u v') : v = v' := by
  funext k
  obtain ⟨i,d,hi,hd,he⟩ := aligned_cover hp b k
  rw [← he,← part_triple v i hd,← part_triple v' i hd,h i hi,h' i hi]

theorem point_perform (hp : 2*a+5 ≤ p) (hb : b < period a) (l : Local)
    (reserved w : Mask p) (u : Data p) :
    run (pointWord a b l) u = perform a reserved w (.point b l) u := by
  apply parallel_ext (by omega) (point_semantics hp hb l u)
  intro i hi
  have hn (d : Nat) (hd : 0 < d) (hd' : d < 3) : phase a (shift i d) ≠ b := by
    intro e
    have h := phase_align e
    rw [shift_mod3 (by omega),hi] at h
    omega
  simp only [triple,perform,hn 1 (by decide) (by decide),hn 2 (by decide) (by decide),
    ↓reduceIte,unary]
  split <;> rfl

/-! Add one physical bulk letter. No port input has been added to the
    two reflection letters or to the fixed-color letters. -/
abbrev Physical := Option Letter

def act (reserved w : Mask p) : Physical → Data p → Data p
  | none, u => bulk reserved w u
  | some g, u => exec g u

def play (reserved w : Mask p) : List Physical → Data p → Data p
  | [],u => u
  | g::gs,u => play reserved w gs (act reserved w g u)

theorem act_twice (hp : 0 < p) (reserved w : Mask p) (g : Physical) (u : Data p) :
    act reserved w g (act reserved w g u) = u := by
  cases g with
  | none => funext i; exact low_twice _ _
  | some g => exact involution hp g u

theorem play_append (reserved w : Mask p) (g h : List Physical) (u : Data p) :
    play reserved w (g++h) u = play reserved w h (play reserved w g u) := by
  induction g generalizing u with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,play,ih]

theorem play_some (reserved w : Mask p) (g : Word) (u : Data p) :
    play reserved w (g.map some) u = run g u := by
  induction g generalizing u with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,play,run,act,ih]

/-- Partial expansion; correctness is restricted to the two PortFree
    constructors. In particular it is not asserted for minus. -/
def expand (a : Nat) : Cmd → List Physical
  | .readBulk => [none]
  | .point r l => (pointWord a r l).map some
  | _ => []

theorem expand_letter (hp : 2*a+5 ≤ p) (c : Cmd) (hc : PortFree a c)
    (reserved w : Mask p) (u : Data p) :
    play reserved w (expand a c) u = perform a reserved w c u := by
  cases c with
  | readBulk => rfl
  | point r l => rw [expand,play_some,point_perform hp hc l reserved w]
  | special => exact False.elim hc
  | minus => exact False.elim hc

theorem expand_bound (c : Cmd) (hc : PortFree a c) : (expand a c).length ≤ 224*period a := by
  cases c with
  | readBulk =>
    have h := period_pos a
    change 1 ≤ _
    omega
  | point r l => rw [expand,List.length_map]; exact point_bound hc l
  | special => exact False.elim hc
  | minus => exact False.elim hc

theorem play_expansion (hp : 2*a+5 ≤ p) (cs : List Cmd) (h : ∀ c ∈ cs, PortFree a c)
    (reserved w : Mask p) (u : Data p) :
    play reserved w (cs.flatMap (expand a)) u = Sweep.run a reserved w cs u := by
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,play_append,expand_letter hp c (h c (List.mem_cons_self ..)),
        Sweep.run,ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]

def physicalBulk (a : Nat) : List Physical := (bulkWord a).flatMap (expand a)

theorem physical_bulk_bound (a : Nat) :
    (physicalBulk a).length ≤ (7*Wiring.width a+1)*(224*period a) := by
  obtain ⟨hl,hp⟩ := bulkWord_size a
  unfold physicalBulk
  rw [← hl]
  suffices ∀ cs : List Cmd, (∀ c ∈ cs, PortFree a c) →
      (cs.flatMap (expand a)).length ≤ cs.length*(224*period a) from this _ hp
  intro cs hs
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun g hg => hs g (List.mem_cons_of_mem _ hg)))
      (expand_bound c (hs c (List.mem_cons_self ..)))

theorem bulk_simulation (ha : 0 < a) (hp : 2*a+5 ≤ p)
    (reserved v : Mask p) (hr : Reserved reserved) (hv : Fresh a v)
    (x : Clock) (u : Data p) :
    play reserved (newMask a v x) (physicalBulk a) u = bulk reserved v u := by
  rw [physicalBulk,play_expansion hp _ (bulkWord_size a).2,
      run_bulkWord ha reserved v hr hv]

theorem period_bound (a : Nat) : period a ≤ 64 * (Wiring.width a)^2 := by
  have h : period a = 243 * (3^a * 3^a) := by
    unfold period
    rw [show 2*a+5 = 5+(a+a) by omega,Nat.pow_add,Nat.pow_add]
  have hh : (Wiring.width a)^2 = 4 * (3^a * 3^a) := by
    unfold Wiring.width
    rw [Nat.pow_two,show 4 = (2:Nat)*2 by rfl]
    ac_rfl
  rw [h,hh]
  omega

theorem cubic_bulk_bound (a : Nat) :
    (physicalBulk a).length ≤ 2^17 * (Wiring.width a)^3 := by
  have hs : 0 < Wiring.width a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hl : 7*Wiring.width a+1 ≤ 8*Wiring.width a := by omega
  apply Nat.le_trans (physical_bulk_bound a)
  apply Nat.le_trans (Nat.mul_le_mul hl (Nat.mul_le_mul_left 224 (period_bound a)))
  have he : 8*Wiring.width a * (224*(64*(Wiring.width a)^2)) =
      (8*224*64) * (Wiring.width a)^3 := by
    rw [Nat.pow_succ (Wiring.width a) 2]
    ac_rfl
  rw [he]
  exact Nat.mul_le_mul_right _ (by decide)

def controlPlay (reserved w : Mask p) (flag : Bool) : List Physical → Data p → Data p
  | [],u => u
  | g::gs,u =>
      controlPlay reserved w flag gs (if flag then act reserved w g u else u)

theorem controlPlay_eq (reserved w : Mask p) (flag : Bool) (gs : List Physical) (u : Data p) :
    controlPlay reserved w flag gs u = if flag then play reserved w gs u else u := by
  induction gs generalizing u with
  | nil => cases flag <;> rfl
  | cons g gs ih =>
    cases flag <;> simp only [controlPlay,play,ih,↓reduceIte,Bool.false_eq_true]

/-- The entire physical bulk compiler, including a letterwise external control.
    No point or residue-class gate remains in the word. -/
theorem physical_bulk (a : Nat) (ha : 0 < a) :
    ∃ gs : List Physical, gs.length ≤ 2^17 * (Wiring.width a)^3 ∧
    ∀ p, 2*a+5 ≤ p → ∀ reserved v : Mask p, Reserved reserved → Fresh a v →
      ∀ (x : Fin (Wiring.width a) → Bool) (u : Data p),
        let w := newMask a v (clockInput x)
        play reserved w gs u = bulk reserved v u ∧
        ∀ flag, controlPlay reserved w flag gs u = if flag then bulk reserved v u else u := by
  refine ⟨physicalBulk a,cubic_bulk_bound a,?_⟩
  intro p hp reserved v hr hv x u
  have h := bulk_simulation ha hp reserved v hr hv (clockInput x) u
  refine ⟨h,?_⟩
  intro flag
  rw [controlPlay_eq,h]

/-! A uniform row support for every one of these physical letters.
    This is a cell-level statement, not the final bit-level RowLaw. -/
def inputs (i : Site p) : List (Site p) :=
  [i,mirror0 i,mirror1 i,tileBase i,shift (tileBase i) 1,shift (tileBase i) 2]

theorem inputs_length (i : Site p) : (inputs i).length = 6 := rfl

theorem row_agree (reserved w w' : Mask p) (g : Physical) (u v : Data p) (i : Site p)
    (hu : ∀ k ∈ inputs i, u k = v k)
    (hw : reserved i = false → w i = w' i) :
    act reserved w g u i = act reserved w' g v i := by
  have ht : triple u (tileBase i) = triple v (tileBase i) := by
    rw [triple,triple,hu (tileBase i) (by simp [inputs]),
        hu (shift (tileBase i) 1) (by simp [inputs]),
        hu (shift (tileBase i) 2) (by simp [inputs])]
  rcases g with _|(_|_|⟨x,y⟩|⟨x,y⟩)
  · have h : bulkMask reserved w i = bulkMask reserved w' i := by
      cases hr : reserved i with
      | false => simp [bulkMask,hr,hw hr]
      | true => simp [bulkMask,hr]
    simp only [act,bulk,h,hu i (by simp [inputs])]
  · exact hu _ (by simp [inputs])
  · exact hu _ (by simp [inputs])
  · simp only [act,exec,paint,ht]
  · simp only [act,exec,paint,ht]

theorem no_reserved_reads (reserved w w' : Mask p)
    (hw : ∀ i, reserved i = false → w i = w' i) (gs : List Physical) (u : Data p) :
    play reserved w gs u = play reserved w' gs u := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih =>
    have h : act reserved w g u = act reserved w' g u := by
      funext i
      exact row_agree _ _ _ _ _ _ _ (fun _ _ => rfl) (hw i)
    rw [play,play,h,ih]

#print axioms aligned_cover
#print axioms aligned_unique
#print axioms outside
#print axioms dye_iff
#print axioms paint_read
#print axioms involution
#print axioms run_left
#print axioms undo_right
#print axioms color_intersection
#print axioms comm_at_q
#print axioms cycle_semantics
#print axioms cycle_length
#print axioms class_cycle
#print axioms cycle_frame_semantics
#print axioms double_semantics
#print axioms double_bound
#print axioms product_semantics
#print axioms product_bound
#print axioms point_perform
#print axioms point_bound
#print axioms play_expansion
#print axioms act_twice
#print axioms physical_bulk
#print axioms row_agree
#print axioms no_reserved_reads

end ReturnFocus.ClassGate
