import ClassGate

/-!
Compiling a guarded shear. First count one full mask read as one macro;
at the end it expands into the bulk letter and 64 reserved-edge letters.
The readings at different anchors need not agree.
-/

namespace ReturnFocus.MaskGate

open ReturnFocus.Sweep
open ReturnFocus.ClassGate
open ReturnFocus.Ring
open ReturnFocus.Wiring (period width)

variable {a b p n m : Nat}

abbrev Macro := List Physical
abbrev Signal := (p : Nat) → Mask p → Site p → Bool
def allOn : Signal := fun _ _ _ => true
def bitAt (e : Lit) : Signal := fun _ w i => w (shift i e.1) == e.2
def execM (w : Mask p) := play (fun _ => false) w

/-- Fixed word, independent of p, the mask and all data. Includes the
    non-selected triples on this same alignment. -/
def Has (a b n : Nat) (s : Signal) (f : Triple → Triple) : Prop :=
  ∃ cs : Macro, cs.length ≤ n*period a ∧
    ∀ p, 2*a+5 ≤ p → ∀ (w : Mask p) (u : Data p) (i : Site p), i.val%3 = b%3 →
      triple (execM w cs u) i =
        if phase a i = b ∧ s p w i = true then f (triple u i) else triple u i

variable {s t : Signal} {f g : Triple → Triple}

theorem app (w : Mask p) (cs ds : Macro) (u : Data p) :
    execM w (cs ++ ds) u = execM w ds (execM w cs u) := play_append _ _ _ _ _

theorem weaken (h : Has a b n s f) (hn : n ≤ m) : Has a b m s f := by
  obtain ⟨cs,hl,hh⟩ := h
  exact ⟨cs, Nat.le_trans hl (Nat.mul_le_mul_right _ hn),hh⟩

theorem compose (hf : Has a b n s f) (hg : Has a b m s g) :
    Has a b (n+m) s (fun x => g (f x)) := by
  obtain ⟨cs,hc,fc⟩ := hf
  obtain ⟨ds,hd,gd⟩ := hg
  refine ⟨cs++ds,?_,?_⟩
  · rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add hc hd
  · intro p hp w u i hi
    rw [app,gd p hp w _ i hi,fc p hp w _ i hi]
    split <;> rfl

theorem plain {cs : Word} (hl : cs.length ≤ n*period a)
    (h : ∀ p, 2*a+5 ≤ p → ∀ u : Data p, Parallel a b f u (ClassGate.run cs u)) :
    Has a b n allOn f := by
  refine ⟨cs.map some,by rwa [List.length_map],?_⟩
  intro p hp w u i hi
  simp only [execM,play_some,allOn,and_true]
  exact h p hp u i hi

theorem unconditional (hb : b < period a) (v : Frame) :
    Has a b 14 allOn (Guard.act v) :=
  plain (double_bound hb v) (fun _ hp u => double_semantics hp hb v u)

theorem cycle (hb : b < period a) {x y z : Triple}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Has a b 7 allOn (three x y z) :=
  plain (cycle_bound hb x y z) (fun _ hp u => cycle_semantics hp hb x y z hxy hxz hyz u)

/-! One signed literal controls an XOR on the high bit of the first symbol. -/

def offsetRead (d : Nat) : Macro :=
  (right d).map some ++ [none] ++ (left d).map some

theorem offset_eq (d : Nat) (w : Mask p) (u : Data p) (i : Site p) :
    execM w (offsetRead d) u i = low (w (shift i d)) (u i) := by
  have h := congrFun (undo_right d u) i
  rw [run_left] at h
  simp only [execM,offsetRead,play_append,play_some,play,act,bulk,bulkMask,
    Bool.false_eq_true,↓reduceIte,run_left,h]

theorem offset_len (d : Nat) : (offsetRead d).length = 4*d+1 := by
  simp only [offsetRead,List.length_append,List.length_cons,List.length_nil,
    List.length_map,left_length,right_length]
  omega

def cnot (a b : Nat) : Macro := (pointWord a b .cnot).map some

theorem cnot_eq (hp : 2*a+5 ≤ p) (hb : b < period a) (w : Mask p) (u : Data p)
    (i : Site p) :
    execM w (cnot a b) u i = if phase a i = b then perm .cnot (u i) else u i := by
  unfold cnot execM
  rw [play_some,point_perform hp hb _ (fun _ => false) w]
  rfl

def high (a b d : Nat) : Macro :=
  offsetRead d ++ cnot a b ++ offsetRead d ++ cnot a b

theorem cnot_bit (flag : Bool) (v : Sym) :
    perm .cnot (low flag (perm .cnot (low flag v))) = if flag then perm .flipHi v else v := by
  rcases v with _|j
  · cases flag <;> rfl
  · cases flag <;> cases j <;> rfl

theorem high_eq (hp : 2*a+5 ≤ p) (hb : b < period a) (d : Nat) (w : Mask p)
    (u : Data p) (i : Site p) :
    execM w (high a b d) u i =
      if phase a i = b ∧ w (shift i d) = true then perm .flipHi (u i) else u i := by
  simp only [high,app,cnot_eq hp hb,offset_eq]
  by_cases h : phase a i = b
  · simp [h,cnot_bit]
  · simp [h,low_twice]

def B : Triple → Triple := unary (perm .flipHi)

theorem B_twice (v : Triple) : B (B v) = v := by
  rcases v with ⟨_|j,k⟩
  · rfl
  · cases j <;> rfl

theorem high_pos (hb : b < period a) {d : Nat} (hd : d < period a) :
    Has a b 456 (bitAt (d,true)) B := by
  refine ⟨high a b d,?_,?_⟩
  · have h := point_bound hb .cnot
    simp only [high,cnot,List.length_append,List.length_map,offset_len]
    omega
  · intro p hp w u i hi
    have hn (k : Nat) (hk : 0 < k) (hk' : k < 3) : phase a (shift i k) ≠ b := by
      intro e
      have h := phase_align e
      rw [shift_mod3 (by omega),hi] at h
      omega
    simp only [triple,high_eq hp hb,hn 1 (by decide) (by decide),
      hn 2 (by decide) (by decide),false_and,↓reduceIte,bitAt,beq_iff_eq,B,unary]
    split <;> rfl

theorem high_literal (hb : b < period a) (e : Lit) (he : e.1 < period a) :
    Has a b 680 (bitAt e) B := by
  rcases e with ⟨d,_|_⟩
  · obtain ⟨cs,hl,hc⟩ := high_pos hb (d:=d) he
    have hf : Has a b 224 allOn B :=
      plain (point_bound hb .flipHi) (fun _ hp u => point_semantics hp hb .flipHi u)
    obtain ⟨ds,hk,hf⟩ := hf
    refine ⟨cs ++ ds,?_,?_⟩
    · rw [List.length_append]
      omega
    · intro p hp w u i hi
      rw [app,hf p hp w _ i hi,hc p hp w _ i hi]
      by_cases h : phase a i = b
      · cases hx : w (shift i d) <;> simp [h,bitAt,hx,allOn,B_twice]
      · simp [h]
  · exact weaken (high_pos hb he) (by decide)

/-! Generate a controlled double transposition with one fixed commutator,
    then transport only four named points, not the entire matching. -/

abbrev P := Guard.P
def base : P → Triple
  | .a => (none,none,none)
  | .b => (some .n,none,none)
  | .c => (some .z,none,none)
  | .d => (some .p,none,none)
  | .e => (none,some .z,none)
  | .f => (some .n,some .z,none)

theorem base_inj : Function.Injective base := by
  intro i j
  cases i <;> cases j <;> simp [base]

def double (v : P → Triple) (t : Triple) : Triple :=
  swap (v .c) (v .d) (swap (v .a) (v .b) t)

theorem three_undo {x y z : Triple} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (u : Triple) : three x z y (three x y z u) = u := by
  unfold three
  grind

theorem three_inj {x y z : Triple} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (three x y z) := by
  intro u v h
  rw [← three_undo hxy hxz hyz u,← three_undo hxy hxz hyz v,h]

theorem swap_map (h : Function.Injective f) (x y u : Triple) :
    f (swap x y u) = swap (f x) (f y) (f u) := by
  have e (v : Triple) : f u = f v ↔ u = v := ⟨fun he => h he,fun he => congrArg f he⟩
  unfold swap
  grind

theorem double_map (h : Function.Injective f) (v : P → Triple) (u : Triple) :
    f (double v u) = double (fun j => f (v j)) (f u) := by
  simp only [double,swap_map h]

def spin := three (base .a) (base .c) (base .d)
def unspin := three (base .a) (base .d) (base .c)

/-- B swaps a with d, c with b. Outside the four points the two B's cancel. -/
theorem seed_comm (u : Triple) : B (spin (B (unspin u))) = double base u := by
  rcases u with ⟨_|x,_|y,_|k⟩ <;> try cases x
  all_goals try cases y
  all_goals try cases k
  all_goals rfl

theorem seed (hb : b < period a) (h : Has a b n s B) :
    Has a b (2*n+14) s (double base) := by
  have h₁ : Has a b 7 allOn spin := cycle hb (by simp [base]) (by simp [base]) (by simp [base])
  have h₂ : Has a b 7 allOn unspin := cycle hb (by simp [base]) (by simp [base]) (by simp [base])
  obtain ⟨cs,hl,hc⟩ := h
  obtain ⟨ds,hm,hd⟩ := h₁
  obtain ⟨es,hk,he⟩ := h₂
  refine ⟨es ++ cs ++ ds ++ cs,?_,?_⟩
  · simp only [List.length_append,Nat.add_mul,Nat.mul_assoc]
    omega
  · intro p hp w u i hi
    simp only [app,hc p hp w _ i hi,hd p hp w _ i hi,he p hp w _ i hi,allOn,and_true]
    by_cases h : phase a i = b
    · have hi' (v : Triple) : spin (unspin v) = v :=
        three_undo (x:=base .a) (y:=base .d) (z:=base .c)
          (by simp [base]) (by simp [base]) (by simp [base]) _
      cases s p w i <;> simp [h,seed_comm,hi']
    · simp [h]

theorem transport (hb : b < period a) {v : P → Triple} (h : Has a b n s (double v))
    {x y z : Triple} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Has a b (n+14) s (double (fun j => three x y z (v j))) := by
  obtain ⟨cs,hl,hc⟩ := h
  obtain ⟨ds,hm,hd⟩ := cycle hb hxy hxz hyz
  obtain ⟨es,hk,he⟩ := cycle hb hxz hxy (Ne.symm hyz)
  refine ⟨es ++ cs ++ ds,?_,?_⟩
  · simp only [List.length_append,Nat.add_mul]
    omega
  · intro p hp w u i hi
    simp only [app,hc p hp w _ i hi,hd p hp w _ i hi,he p hp w _ i hi,allOn,and_true]
    by_cases h : phase a i = b
    · have hu := three_undo hxz hxy (Ne.symm hyz)
      cases s p w i <;> simp [h,double_map (three_inj hxy hxz hyz),hu]
    · simp [h]

theorem route (hb : b < period a) (h : Has a b n s (double base)) (v : Frame)
    (js : List P) (hj : ∀ j ∈ js, j ≠ .e ∧ j ≠ .f) :
    ∃ t : P → Triple, Function.Injective t ∧
      (∀ j ∈ js, t j = v.pt j) ∧ Has a b (n+14*js.length) s (double t) := by
  induction js with
  | nil => exact ⟨base,base_inj,by simp,h⟩
  | cons j js ih =>
    obtain ⟨t,ht,hm,hg⟩ := ih (fun k hk => hj k (List.mem_cons_of_mem _ hk))
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    by_cases he : t j = v.pt j
    · refine ⟨t,ht,?_,weaken hg (by omega)⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact he
      · exact hm k hk
    have hr : ∃ k : P, (k = .e ∨ k = .f) ∧ t k ≠ v.pt j := by
      by_cases h' : t .e = v.pt j
      · refine ⟨.f,.inr rfl,?_⟩
        intro hh
        have := ht (h'.trans hh.symm)
        contradiction
      · exact ⟨.e,.inl rfl,h'⟩
    obtain ⟨k,hk,hneq⟩ := hr
    have hfree (l : P) (hl : l ∈ j::js) : t l ≠ t k := by
      intro hh
      have hlk := ht hh
      have hlf := hj l hl
      rcases hk with rfl|rfl
      · exact hlf.1 hlk
      · exact hlf.2 hlk
    have hfk := hfree j (List.mem_cons_self ..)
    refine ⟨fun l => three (t j) (v.pt j) (t k) (t l),?_,?_,
      transport hb hg he hfk (Ne.symm hneq)⟩
    · intro x y h'
      exact ht (three_inj he hfk (Ne.symm hneq) h')
    · intro l hl
      have hfl := hfree l hl
      rcases List.mem_cons.mp hl with rfl|hl
      · simp [three]
      · have hml := hm l hl
        have hlj : l ≠ j := by intro h'; subst l; exact he hml
        have hx : t l ≠ t j := fun h' => hlj (ht h')
        have hy : t l ≠ v.pt j := fun h' => hlj ((named v l j).mp (hml.symm.trans h'))
        change three (t j) (v.pt j) (t k) (t l) = v.pt l
        unfold three
        grind

theorem frame_double (v : Frame) (u : Triple) : double v.pt u = Guard.act v u := by
  cases he : v.tag u with
  | none => simp [double,swap,Guard.act,he,unnamed v u he]
  | some j =>
    rw [← v.encode _ _ he]
    cases j <;> simp [double,swap,Guard.act,v.decode,named,Guard.D]

theorem literal_double (hb : b < period a) (e : Lit) (he : e.1 < period a) (v : Frame) :
    Has a b 1430 (bitAt e) (Guard.act v) := by
  have hs := seed hb (high_literal hb e he)
  obtain ⟨t,_,hm,hg⟩ := route hb hs v [.a,.b,.c,.d] (by
    intro j hj
    cases j <;> simp_all)
  have eq : double t = Guard.act v := by
    funext u
    rw [← frame_double]
    simp only [double,hm .a (by simp),hm .b (by simp),hm .c (by simp),hm .d (by simp)]
  rw [eq] at hg
  exact hg

/-! Balanced AND of the literals, with the same word for every assignment. -/
def both (s t : Signal) : Signal := fun p w i => s p w i && t p w i

theorem comm (v : Frame)
    (hl : Has a b n s (Guard.act (Guard.turn v Guard.leftTurn)))
    (hr : Has a b m t (Guard.act (Guard.turn v Guard.rightTurn))) :
    Has a b (2*n+2*m) (both s t) (Guard.act v) := by
  obtain ⟨cs,hc,fc⟩ := hl
  obtain ⟨ds,hd,gd⟩ := hr
  refine ⟨ds ++ cs ++ ds ++ cs,?_,?_⟩
  · simp only [List.length_append,Nat.add_mul,Nat.mul_assoc]
    omega
  · intro p hp w u i hi
    simp only [app,fc p hp w _ i hi,gd p hp w _ i hi,both]
    by_cases h : phase a i = b
    · by_cases hs : s p w i = true <;> by_cases ht : t p w i = true <;>
        simp [h,hs,ht,Guard.act_twice,Guard.commutator]
    · simp [h]

def read (ls : List Lit) (j : Nat) : Signal :=
  if hj : j < ls.length then bitAt ls[j] else allOn

def reader (ls : List Lit) (w : Mask p) (i : Site p) (j : Nat) (_ : Unit) :=
  read ls j p w i

def blockTest (ls : List Lit) (h k : Nat) : Signal := fun _ w i =>
  Guard.good (reader ls w i) () h k

def checks (ls : List Lit) : Signal := fun _ w i => test w i ls

theorem block_has (hb : b < period a) (ls : List Lit)
    (hls : ∀ e ∈ ls, e.1 < period a) (v : Frame) (h k : Nat) :
    Has a b (1430*(2^h*2^h)) (blockTest ls h k) (Guard.act v) := by
  induction h generalizing v k with
  | zero =>
    change Has a b 1430 (read ls k) (Guard.act v)
    unfold read
    split
    next hk => exact literal_double hb _ (hls _ (List.getElem_mem hk)) v
    next => exact weaken (unconditional hb v) (by decide)
  | succ h ih =>
    have hx := comm v (ih (Guard.turn v Guard.leftTurn) k)
      (ih (Guard.turn v Guard.rightTurn) (k+2^h))
    apply weaken hx
    simp only [Nat.pow_succ,Nat.mul_two,Nat.mul_add,Nat.add_mul]
    omega

theorem block_all (ls : List Lit) {h : Nat} (hh : ls.length ≤ 2^h) :
    blockTest ls h 0 = checks ls := by
  funext p w i
  apply Bool.eq_iff_iff.mpr
  unfold blockTest checks test
  rw [Guard.good_interval,List.all_eq_true]
  constructor
  · intro hc e he
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
    have hr := hc j (Nat.zero_le _) (by omega)
    simpa only [reader,read,hj,↓reduceDIte,bitAt] using hr
  · intro hc j _ _
    by_cases hj : j < ls.length
    · simp only [reader,read,hj,↓reduceDIte,bitAt]
      exact hc _ (List.getElem_mem hj)
    · simp [reader,read,hj,allOn]

def cost (ls : List Lit) := 5720 * (ls.length+1)^2

theorem all_double (hb : b < period a) (ls : List Lit) (hls : ∀ e ∈ ls, e.1 < period a)
    (v : Frame) : Has a b (cost ls) (checks ls) (Guard.act v) := by
  obtain ⟨h,h₁,h₂⟩ := Guard.cover ls.length
  have hx := block_has hb ls hls v h 0
  rw [block_all ls (by omega)] at hx
  apply weaken hx
  have hs := Guard.square_le (ls.length+1) h h₂
  unfold cost
  omega

theorem all_three (hb : b < period a) (ls : List Lit) (hls : ∀ e ∈ ls, e.1 < period a)
    (v : Frame) : Has a b (2 * cost ls) (checks ls) (Guard.cycle3 v) := by
  have he : Guard.cycle3 v =
      fun x => Guard.act v (Guard.act (Guard.turn v Guard.tri) x) :=
    funext (fun x => (Guard.two_doubles v x).symm)
  rw [he,Nat.two_mul]
  exact compose (all_double hb ls hls _) (all_double hb ls hls _)

/-! Subtract the neighboring live trit, or zero on a dead neighbor.
    There are two nonzero neighbors and four possible third symbols. -/

noncomputable def makeFrame (v : P → Triple) (hv : Function.Injective v) : Frame := by
  classical
  exact {
    pt := v
    tag := fun t => if h : ∃ j, v j = t then some h.choose else none
    decode := by
      intro j
      have h : ∃ i, v i = v j := ⟨j,rfl⟩
      rw [dite_eq_left h]
      exact congrArg some (hv h.choose_spec)
    encode := by
      intro t j he
      split at he
      next h => rw [← Option.some.inj he]; exact h.choose_spec
      next => contradiction
  }

def neighbor : Bool → T
  | false => .p
  | true => .n

def points (r : Bool) (k : Sym) : P → Triple
  | .a => (some .z,some (neighbor r),k)
  | .b => (some (neg (neighbor r)),some (neighbor r),k)
  | .e => (some (neighbor r),some (neighbor r),k)
  | .c => (none,some (neighbor r),k)
  | .d => (none,none,k)
  | .f => (some .z,none,k)

theorem points_inj (r : Bool) (k : Sym) : Function.Injective (points r k) := by
  intro i j
  cases r <;> cases i <;> cases j <;> simp [points,neighbor,neg]

noncomputable def family (r : Bool) (k : Sym) := makeFrame (points r k) (points_inj r k)

def minus (t : Triple) : Triple :=
  (t.1.map (fun u => sub u (t.2.1.getD T.z)),t.2)

local instance : DecidableEq T := by
  intro x y
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

def slice (r : Bool) (k : Sym) (t : Triple) : Triple :=
  if t.2 = (some (neighbor r),k) then minus t else t

theorem slice_eq (r : Bool) (k : Sym) (t : Triple) :
    Guard.cycle3 (family r k) t = slice r k t := by
  rw [← frame_three]
  change three (points r k .a) (points r k .b) (points r k .e) t = _
  rcases t with ⟨u,tail⟩
  by_cases h : tail = (some (neighbor r),k)
  · subst tail
    rcases u with _|x
    · cases r <;> simp [three,points,neighbor,slice,minus]
    · cases r <;> cases x <;> simp [three,points,neighbor,neg,slice,minus,sub,add]
  · simp [three,points,slice,h]

def line (k : Sym) (t : Triple) := if t.2.2 = k then minus t else t

theorem line_eq (k : Sym) (t : Triple) :
    slice true k (slice false k t) = line k t := by
  rcases t with ⟨u,v,j⟩
  by_cases h : j = k
  · subst j
    rcases v with _|y
    · simp [slice,line,minus,sub,neg]
    · cases y <;> simp [slice,line,minus,neighbor,sub,neg]
  · simp [slice,line,h]

theorem minus_eq (t : Triple) :
    line (some .n) (line (some .p) (line (some .z) (line none t))) = minus t := by
  rcases t with ⟨u,v,_|k⟩
  · rfl
  · cases k <;> rfl

theorem line_gate (hb : b < period a) (ls : List Lit) (hls : ∀ e ∈ ls, e.1 < period a)
    (k : Sym) : Has a b (4 * cost ls) (checks ls) (line k) := by
  have h (r : Bool) : Has a b (2 * cost ls) (checks ls) (slice r k) := by
    rw [← funext (slice_eq r k)]
    exact all_three hb ls hls _
  rw [← funext (line_eq k),show 4*cost ls = 2*cost ls + 2*cost ls by omega]
  exact compose (h false) (h true)

theorem minus_gate (hb : b < period a) (ls : List Lit) (hls : ∀ e ∈ ls, e.1 < period a) :
    Has a b (16 * cost ls) (checks ls) minus := by
  have h := line_gate hb ls hls
  rw [← funext minus_eq,show 16*cost ls =
      4*cost ls+4*cost ls+4*cost ls+4*cost ls by omega]
  exact compose (compose (compose (h none) (h (some .z))) (h (some .p))) (h (some .n))

/-- The macro expansion of minus agrees with the entire Sweep.Cmd output,
    not only with the values at the starts of the selected triples. -/
theorem minus_macro (hb : b < period a) (ls : List Lit) (hls : ∀ e ∈ ls, e.1 < period a) :
    ∃ cs : Macro, cs.length ≤ (16 * cost ls) * period a ∧
      ∀ p, 2*a+5 ≤ p → ∀ (reserved w : Mask p) (u : Data p),
        execM w cs u = perform a reserved w (.minus b ls) u := by
  obtain ⟨cs,hl,hh⟩ := minus_gate hb ls hls
  refine ⟨cs,hl,?_⟩
  intro p hp reserved w u
  funext k
  obtain ⟨i,d,hi,hd,he⟩ := aligned_cover (by omega : 0 < p) b k
  have hn (j : Nat) (hj : 0 < j) (hj' : j < 3) : phase a (shift i j) ≠ b := by
    intro e
    have h := phase_align e
    rw [shift_mod3 (by omega),hi] at h
    omega
  have h : triple (execM w cs u) i = triple (perform a reserved w (.minus b ls) u) i := by
    rw [hh p hp w u i hi]
    simp only [checks,triple,perform,minus,hn 1 (by decide) (by decide),
      hn 2 (by decide) (by decide),false_and,↓reduceIte]
    split <;> grind
  rw [← he,← part_triple (execM w cs u) _ hd,
      ← part_triple (perform a reserved w (.minus b ls) u) _ hd,h]

/-! Split the full-mask macro according to the actual 64 reserved edges.
    `plane none` is the bulk gate; each `plane (some h)` acts on just
    the eligible site numbered h, using the value wired to that site. -/

abbrev Port := Fin 64

def slot (i : Site p) : Option Port :=
  if h : i.val%3 ≠ 0 ∧ 2*(i.val/3)+(i.val%3-1) < 64 then
    some ⟨2*(i.val/3)+(i.val%3-1),h.2⟩ else none

def reserved (p : Nat) : Mask p := fun i => (slot i).isSome

theorem slot_some (i : Site p) (h : Port) :
    slot i = some h ↔ i.val = 3*(h.val/2)+1+h.val%2 := by
  unfold slot
  split
  · rw [Option.some.injEq,Fin.ext_iff]
    simp only
    omega
  · simp only [reduceCtorEq,false_iff]
    omega

theorem reserved_eq (i : Site p) : reserved p i =
    decide (i.val%3 ≠ 0 ∧ 2*(i.val/3)+(i.val%3-1) < 64) := by
  unfold reserved slot
  split <;> simp_all

theorem reserved_ok (p : Nat) : Reserved (reserved p) := by
  intro i hi hd
  rw [reserved_eq] at hi
  exact (of_decide_eq_true hi).1 (Nat.mod_eq_zero_of_dvd hd)

inductive Op where
  | fixed (l : Letter)
  | plane (h : Option Port)

def applyOp (w : Mask p) : Op → Data p → Data p
  | .fixed l, u => exec l u
  | .plane h, u => fun i => if slot i = h then low (w i) (u i) else u i

def eval (w : Mask p) : List Op → Data p → Data p
  | [],u => u
  | g::gs,u => eval w gs (applyOp w g u)

theorem op_involution (hp : 0 < p) (w : Mask p) (g : Op) (u : Data p) :
    applyOp w g (applyOp w g u) = u := by
  cases g with
  | fixed l => exact involution hp l u
  | plane h =>
    funext i
    simp only [applyOp]
    split <;> simp [low_twice]

theorem none_bulk (w : Mask p) (u : Data p) :
    applyOp w (.plane none) u = bulk (reserved p) w u := by
  funext i
  have hlow (x : Sym) : low false x = x := by
    rcases x with _|j
    · rfl
    · cases j <;> rfl
  cases h : slot i <;> simp [applyOp,bulk,bulkMask,reserved,h,hlow]

theorem eval_append (w : Mask p) (gs hs : List Op) (u : Data p) :
    eval w (gs++hs) u = eval w hs (eval w gs u) := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append,eval,ih]

theorem plane_run (w : Mask p) (hs : List (Option Port)) (hh : hs.Nodup)
    (u : Data p) (i : Site p) :
    eval w (hs.map Op.plane) u i =
      if slot i ∈ hs then low (w i) (u i) else u i := by
  induction hs generalizing u with
  | nil => simp [eval]
  | cons h hs ih =>
    rw [List.nodup_cons] at hh
    rw [List.map_cons,eval,ih hh.2]
    by_cases he : slot i = h
    · simp [applyOp,he,hh.1]
    · simp [applyOp,he]

def planes : List (Option Port) := none :: (List.finRange 64).map some

theorem planes_nodup : planes.Nodup := by
  rw [planes,List.nodup_cons]
  constructor
  · simp
  · suffices ∀ xs : List Port, xs.Nodup → (xs.map some).Nodup from
      this _ (List.nodup_finRange _)
    intro xs h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons,List.nodup_cons]
      exact ⟨by simp [h.1],ih h.2⟩

theorem planes_cover (t : Option Port) : t ∈ planes := by
  cases t <;> simp [planes]

def expandOne : Physical → List Op
  | none => planes.map Op.plane
  | some l => [.fixed l]

theorem expand_one (w : Mask p) (l : Physical) (u : Data p) :
    eval w (expandOne l) u = act (fun _ => false) w l u := by
  cases l with
  | some l => rfl
  | none =>
    funext i
    rw [expandOne,plane_run w planes planes_nodup,ite_eq_left (planes_cover _)]
    rfl

def expandM (cs : Macro) := cs.flatMap expandOne

theorem expand_size (cs : Macro) : (expandM cs).length ≤ cs.length * 65 := by
  apply Wiring.flat_length
  intro g
  cases g with
  | none => simp [expandOne,planes]
  | some => exact Nat.le_of_lt (by decide : 1 < 65)

theorem expand_eval (cs : Macro) (w : Mask p) (u : Data p) :
    eval w (expandM cs) u = execM w cs u := by
  unfold expandM execM
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,eval_append,expand_one,ih,play]

/-! Compile all ordinary Sweep commands. Physical cost is now counted
    after expansion of every full-mask macro, not before. -/

def budget (a : Nat) := 2^25 * (width a)^2 * period a

theorem width_lb (a : Nat) : 2 ≤ width a := by
  unfold width
  have h : 0 < 3^a := Nat.pow_pos (by decide)
  omega

theorem budget_pos (a : Nat) : 224 * period a ≤ budget a := by
  unfold budget
  have h : 0 < (width a)^2 := Nat.pow_pos (by have := width_lb a; omega)
  exact Nat.mul_le_mul_right _ (by omega)

theorem minus_bound (ls : List Lit) (h : ls.length ≤ width a + 1) :
    (16 * cost ls) * period a * 65 ≤ budget a := by
  have hw := width_lb a
  have hs : (ls.length+1)^2 ≤ 4*(width a)^2 := by
    have he := Nat.pow_le_pow_left (show ls.length+1 ≤ 2*width a by omega) 2
    rw [Nat.mul_pow] at he
    exact he
  unfold cost budget
  rw [show 16*(5720*(ls.length+1)^2)*period a*65 =
      (16*5720*65*(ls.length+1)^2)*period a by ac_rfl]
  exact Nat.mul_le_mul_right _ (by omega)

theorem eval_fixed (w : Mask p) (cs : Word) (u : Data p) :
    eval w (cs.map Op.fixed) u = ClassGate.run cs u := by
  induction cs generalizing u with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons,eval,applyOp,ih,ClassGate.run]

theorem ordinary_word (c : Cmd) (hc : Ordinary a c) :
    ∃ gs : List Op, gs.length ≤ budget a ∧
      ∀ p, 2*a+5 ≤ p → ∀ (w : Mask p) (u : Data p),
        eval w gs u = perform a (reserved p) w c u := by
  cases c with
  | special => exact False.elim hc
  | readBulk =>
    refine ⟨[.plane none],?_,?_⟩
    · change 1 ≤ budget a
      have h := period_pos a
      have h' := budget_pos a
      omega
    · intro p _ w u
      exact none_bulk w u
  | point r l =>
    refine ⟨(pointWord a r l).map Op.fixed,?_,?_⟩
    · rw [List.length_map]
      exact Nat.le_trans (point_bound hc l) (budget_pos a)
    · intro p hp w u
      rw [eval_fixed,point_perform hp hc l (reserved p) w]
  | minus r ls =>
    obtain ⟨hr,hk,hls⟩ := hc
    obtain ⟨cs,hl,he⟩ := minus_macro hr ls hls
    refine ⟨expandM cs,?_,?_⟩
    · exact Nat.le_trans (expand_size cs)
        (Nat.le_trans (Nat.mul_le_mul_right 65 hl) (minus_bound ls hk))
    · intro p hp w u
      rw [expand_eval,he p hp (reserved p)]

theorem ordinary_list (cs : List Cmd) (hc : ∀ c ∈ cs, Ordinary a c) :
    ∃ gs : List Op, gs.length ≤ cs.length * budget a ∧
      ∀ p, 2*a+5 ≤ p → ∀ (w : Mask p) (u : Data p),
        eval w gs u = Sweep.run a (reserved p) w cs u := by
  induction cs with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨xs,hx,fx⟩ := ordinary_word c (hc c (List.mem_cons_self ..))
    obtain ⟨ys,hy,fy⟩ := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    refine ⟨xs++ys,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add hy hx
    · intro p hp w u
      rw [eval_append,fx p hp,fy p hp,Sweep.run]

theorem full_bound (a : Nat) :
    width a * (period a - 1) * budget a ≤ 2^37 * (width a)^7 := by
  have hn : width a * (period a - 1) ≤ width a * period a :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  apply Nat.le_trans (Nat.mul_le_mul_right (budget a) hn)
  unfold budget
  have hr := period_bound a
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (width a) hr)
    (Nat.mul_le_mul_left (2^25 * (width a)^2) hr))
  rw [show 2^37 = (2:Nat)^25 * 64 * 64 by decide,
      show (width a)^7 = width a * (width a)^2 * (width a)^2 * (width a)^2 by
        rw [← Nat.pow_succ',← Nat.pow_add,← Nat.pow_add]]
  exact Nat.le_of_eq (by ac_rfl)

/-- The ordinary word is fixed before choosing p, the mask or the data. -/
theorem repair_physical (a : Nat) :
    ∃ gs : List Op, gs.length ≤ 2^37 * (width a)^7 ∧
      ∀ p, 2*a+5 ≤ p → ∀ (w : Mask p) (u : Data p),
        eval w gs u = repairs a w u (width a) := by
  obtain ⟨hl,ho⟩ := repairWord_size (Nat.le_refl (width a))
  obtain ⟨gs,hg,he⟩ := ordinary_list _ ho
  refine ⟨gs,?_,?_⟩
  · rw [hl] at hg
    exact Nat.le_trans hg (full_bound a)
  · intro p hp w u
    rw [he p hp,run_repairWord (Nat.le_refl _)]

/-- One new-wiring ring step and the *same* ordinary word for every old
    mask, including arbitrary extra cuts and dead symbols. -/
theorem ring_physical (a : Nat) :
    ∃ gs : List Op, gs.length ≤ 2^37 * (width a)^7 ∧
      ∀ p, 2*a+5 ≤ p → ∀ v : Mask p, Fresh a v →
        ∀ (x : Fin (width a) → Bool) (u : Data p),
          let w := newMask a v (clockInput x)
          eval w gs (sync w u) =
            if zero (clockInput x) (width a) then sync v u else u := by
  obtain ⟨gs,hl,he⟩ := repair_physical a
  refine ⟨gs,hl,?_⟩
  intro p hp v hv x u
  dsimp only
  rw [he p hp]
  exact ring_step hp v hv (clockInput x) u

#print axioms offset_eq
#print axioms high_eq
#print axioms high_literal
#print axioms seed_comm
#print axioms route
#print axioms literal_double
#print axioms block_has
#print axioms block_all
#print axioms all_double
#print axioms all_three
#print axioms slice_eq
#print axioms minus_gate
#print axioms minus_macro
#print axioms slot_some
#print axioms reserved_eq
#print axioms op_involution
#print axioms none_bulk
#print axioms planes_nodup
#print axioms expand_eval
#print axioms expand_size
#print axioms ordinary_word
#print axioms ordinary_list
#print axioms full_bound
#print axioms repair_physical
#print axioms ring_physical

end ReturnFocus.MaskGate
