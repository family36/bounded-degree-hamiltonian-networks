prelude
import Init.Omega
import Init.Data.Bool
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop
import Init.TacticsExtra

/-!
A compiler from one target, signed controls and one dirty spare wire
to chronological NOT, CNOT and Toffoli words. The wire type need not
carry an ordering, cardinality or a collection of spare initial values.
-/

namespace ReturnFocus.Borrow

abbrev State (ι : Type) := ι → Bool

inductive Gate (ι : Type) where
  | neg (t : ι)
  | cx (a t : ι)
  | ccx (a b t : ι)

abbrev Word (ι : Type) := List (Gate ι)

variable {ι : Type}

def Gate.Valid : Gate ι → Prop
  | .neg _ => True
  | .cx a t => a ≠ t
  | .ccx a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t

def Gate.pins : Gate ι → List ι
  | .neg t => [t]
  | .cx a t => [a,t]
  | .ccx a b t => [a,b,t]

/-- No wire outside the given bank occurs, not even temporarily. -/
def Legal (bank : List ι) (w : Word ι) :=
  ∀ g ∈ w, g.Valid ∧ ∀ i ∈ g.pins, i ∈ bank

theorem Legal.append {bank : List ι} {u v : Word ι}
    (hu : Legal bank u) (hv : Legal bank v) : Legal bank (u ++ v) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hu _ h
  · exact hv _ h

theorem Legal.enlarge {l m : List ι} {u : Word ι}
    (hu : Legal l u) (h : ∀ i ∈ l, i ∈ m) : Legal m u := by
  intro g hg
  obtain ⟨hv,hp⟩ := hu g hg
  exact ⟨hv,fun i hi => h i (hp i hi)⟩

variable [DecidableEq ι]

def flip (t : ι) (b : Bool) (x : State ι) : State ι :=
  fun i => if i = t then x i ^^ b else x i

def Gate.act (g : Gate ι) (x : State ι) : State ι :=
  match g with
  | .neg t => flip t true x
  | .cx a t => flip t (x a) x
  | .ccx a b t => flip t (x a && x b) x

def run : Word ι → State ι → State ι
  | [], x => x
  | g :: w, x => run w (g.act x)

@[simp] theorem run_append (u v : Word ι) (x : State ι) :
    run (u ++ v) x = run v (run u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih => exact ih (g.act x)

@[simp] theorem flip_same (t : ι) (b : Bool) (x : State ι) :
    flip t b x t = (x t ^^ b) := by simp [flip]

theorem flip_other {t i : ι} (h : i ≠ t) (b : Bool) (x : State ι) :
    flip t b x i = x i := by simp [flip, h]

omit [DecidableEq ι] in
theorem all_agree (l : List ι) (x y : State ι) (h : ∀ i ∈ l, x i = y i) :
    l.all x = l.all y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem all_flip {l : List ι} {t : ι} (h : t ∉ l) (b : Bool) (x : State ι) :
    l.all (flip t b x) = l.all x := by
  apply all_agree
  intro i hi
  exact flip_other (i:=i) (t:=t) (fun h' => h (h' ▸ hi)) _ _

def effect (cs : List ι) (t : ι) (x : State ι) := flip t (cs.all x) x

private theorem dirty_bit (a b u v : Bool) :
    ((a ^^ ((b ^^ u) && v)) ^^ (((b ^^ u) ^^ u) && v)) = (a ^^ (u && v)) := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

/-- Explicit four-pulse identity. A toggles z; B toggles t, with z
    adjoined to the remaining controls. The original value of z cancels. -/
theorem four (u v : List ι) (t z : ι) (h : (t :: z :: (u ++ v)).Nodup) (x : State ι) :
    effect (z::v) t (effect u z (effect (z::v) t (effect u z x))) =
      effect (u ++ v) t x := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at h
  obtain ⟨⟨htz,htu,htv⟩,⟨hzu,hzv⟩,_⟩ := h
  simp only [effect, List.all_append, List.all_cons, all_flip htu, all_flip htv,
    all_flip hzu, all_flip hzv, flip_same, flip_other (Ne.symm htz)]
  funext i
  by_cases hit : i = t
  · subst i
    simp only [flip_same, flip_other htz, dirty_bit]
  · by_cases hiz : i = z
    · subst i
      simp [flip_other hit]
    · simp only [flip_other hit, flip_other hiz]

/-- At a node with controls a::r, split r in half. The left child
    borrows t, the right child borrows a. No other wires are introduced. -/
def build : Nat → List ι → ι → ι → Word ι
  | 0, _, _, _ => []
  | _+1, [], t, _ => [.neg t]
  | _+1, [a], t, _ => [.cx a t]
  | _+1, [a,b], t, _ => [.ccx a b t]
  | n+1, a::b::c::r, t, z =>
    let rest := b::c::r
    let k := rest.length / 2
    let A := build n (a :: rest.take k) z t
    let B := build n (z :: rest.drop k) t a
    A ++ B ++ A ++ B

def compile (cs : List ι) (t z : ι) : Word ι := build (cs.length+1) cs t z

structure Good (cs : List ι) (t z : ι) (w : Word ι) : Prop where
  legal : Legal (t::z::cs) w
  eq : ∀ x, run w x = effect cs t x

omit [DecidableEq ι] in
private theorem split_ok (a t z : ι) (u v : List ι)
    (h : (t::z::a::(u ++ v)).Nodup) :
    (z::t::a::u).Nodup ∧ (t::a::z::v).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or,
    List.nodup_append] at h ⊢
  obtain ⟨⟨htz,hta,htu,htv⟩,⟨hza,hzu,hzv⟩,⟨hau,hav⟩,hu,hv,_⟩ := h
  exact ⟨⟨⟨Ne.symm htz,hza,hzu⟩,⟨hta,htu⟩,hau,hu⟩,
    ⟨⟨hta,htz,htv⟩,⟨Ne.symm hza,hav⟩,hzv,hv⟩⟩

private theorem combine (a t z : ι) (u v : List ι) (A B : Word ι)
    (h : (t::z::a::(u ++ v)).Nodup) (hA : Good (a::u) z t A) (hB : Good (z::v) t a B) :
    Good (a::(u ++ v)) t z (A ++ B ++ A ++ B) := by
  have h1 : Legal (t::z::a::(u ++ v)) A := by
    apply hA.legal.enlarge
    intro i hi
    simp only [List.mem_cons, List.mem_append] at hi ⊢
    rcases hi with e | e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inl e)))
  have h2 : Legal (t::z::a::(u ++ v)) B := by
    apply hB.legal.enlarge
    intro i hi
    simp only [List.mem_cons, List.mem_append] at hi ⊢
    rcases hi with e | e | e | e
    · exact .inl e
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr (.inr e)))
  refine ⟨((h1.append h2).append h1).append h2,?_⟩
  intro x
  simp only [run_append, hA.eq, hB.eq]
  exact four (a::u) v t z h x

theorem build_good (n : Nat) (cs : List ι) (t z : ι)
    (hn : cs.length < n) (h : (t::z::cs).Nodup) : Good cs t z (build n cs t z) := by
  induction n generalizing cs t z with
  | zero => omega
  | succ n ih =>
    match cs with
    | [] =>
      refine ⟨?_, fun _ => rfl⟩
      simp [build, Legal, Gate.Valid, Gate.pins]
    | [a] =>
      refine ⟨?_, ?_⟩
      · have hta : t ≠ a := by intro e; simp [e] at h
        simp [build, Legal, Gate.Valid, Gate.pins, Ne.symm hta]
      · intro x
        simp [build, run, Gate.act, effect]
    | [a,b] =>
      refine ⟨?_, ?_⟩
      · have hta : t ≠ a := by intro e; simp [e] at h
        have htb : t ≠ b := by intro e; simp [e] at h
        have hab : a ≠ b := by intro e; simp [e] at h
        simp [build, Legal, Gate.Valid, Gate.pins, Ne.symm hta, Ne.symm htb, hab]
      · intro x
        simp [build, run, Gate.act, effect]
    | a::b::c::r =>
      let rest := b::c::r
      let k := rest.length / 2
      have hs : (t::z::a::(rest.take k ++ rest.drop k)).Nodup := by
        rw [List.take_append_drop]
        exact h
      have hsplit := split_ok a t z _ _ hs
      have h1 : (a::rest.take k).length < n := by
        simp only [rest, k, List.length_cons, List.length_take] at hn ⊢
        omega
      have h2 : (z::rest.drop k).length < n := by
        simp only [rest, k, List.length_cons, List.length_drop] at hn ⊢
        omega
      have h' := combine a t z _ _ _ _ hs
        (ih _ z t h1 hsplit.1) (ih _ t a h2 hsplit.2)
      rw [List.take_append_drop] at h'
      rw [build]
      exact h'

theorem compile_good (cs : List ι) (t z : ι) (h : (t::z::cs).Nodup) :
    Good cs t z (compile cs t z) :=
  build_good _ _ _ _ (Nat.lt_succ_self _) h

theorem compile_eq (cs : List ι) (t z : ι) (h : (t::z::cs).Nodup)
    (x : State ι) (i : ι) :
    run (compile cs t z) x i = if i = t then x i ^^ cs.all x else x i := by
  rw [(compile_good cs t z h).eq]
  rfl

theorem compile_legal (cs : List ι) (t z : ι) (h : (t::z::cs).Nodup) :
    Legal (t::z::cs) (compile cs t z) := (compile_good cs t z h).legal

theorem compile_valid (cs : List ι) (t z : ι) (h : (t::z::cs).Nodup) :
    ∀ g ∈ compile cs t z, g.Valid :=
  fun g hg => (compile_legal cs t z h g hg).1

section Size
omit [DecidableEq ι]

/-- For k controls, the two new values of k-1 are floor and ceil
    of half the old value. All four calls fit the next smaller level. -/
theorem build_pow (n : Nat) (cs : List ι) (t z : ι) (d : Nat)
    (h : cs.length ≤ 2^d + 1) : (build n cs t z).length ≤ 4^d := by
  induction n generalizing cs t z d with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    match cs with
    | [] => exact Nat.pow_pos (by decide)
    | [a] => exact Nat.pow_pos (by decide)
    | [a,b] => exact Nat.pow_pos (by decide)
    | a::b::c::r =>
      cases d with
      | zero => simp at h; omega
      | succ d =>
        let rest := b::c::r
        let k := rest.length / 2
        rw [Nat.pow_succ] at h
        have h1 : (a::rest.take k).length ≤ 2^d+1 := by
          simp only [rest, k, List.length_cons, List.length_take] at h ⊢
          omega
        have h2 : (z::rest.drop k).length ≤ 2^d+1 := by
          simp only [rest, k, List.length_cons, List.length_drop] at h ⊢
          omega
        have hA := ih _ z t d h1
        have hB := ih _ t a d h2
        rw [build, Nat.pow_succ]
        change (build n (a::rest.take k) z t ++ build n (z::rest.drop k) t a ++
          build n (a::rest.take k) z t ++ build n (z::rest.drop k) t a).length ≤ _
        simp only [List.length_append]
        omega

theorem compile_pow (cs : List ι) (t z : ι) (d : Nat) (h : cs.length ≤ 2^d+1) :
    (compile cs t z).length ≤ 4^d :=
  build_pow _ _ _ _ _ h

private theorem dyadic (k : Nat) (h : 0 < k) :
    ∃ d : Nat, k ≤ 2^d ∧ 2^d ≤ 2*k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : 0 < k
    · obtain ⟨d, hd, hd'⟩ := ih hk
      by_cases he : k+1 ≤ 2^d
      · exact ⟨d,he,by omega⟩
      · refine ⟨d+1,?_⟩
        rw [Nat.pow_succ]
        omega
    · exact ⟨0,by simp [show k = 0 by omega]⟩

theorem compile_quad (cs : List ι) (t z : ι) (k : Nat) (hk : 0 < k)
    (h : cs.length ≤ k+1) : (compile cs t z).length ≤ 4*k^2 := by
  obtain ⟨d,hd,hu⟩ := dyadic k hk
  have h' := Nat.pow_le_pow_left hu 2
  rw [← Nat.pow_mul, Nat.mul_comm d 2, Nat.pow_mul, Nat.mul_pow] at h'
  exact Nat.le_trans (compile_pow cs t z d (by omega)) h'

theorem compile_pos (cs : List ι) (t z : ι) (h : 0 < cs.length) :
    (compile cs t z).length ≤ 4 * cs.length^2 :=
  compile_quad cs t z _ h (Nat.le_succ _)

theorem compile_size (cs : List ι) (t z : ι) :
    (compile cs t z).length ≤ 4 * cs.length^2 + 1 := by
  by_cases h : 0 < cs.length
  · exact Nat.le_succ_of_le (compile_pos cs t z h)
  · have h' := compile_pow cs t z 0 (by omega)
    omega

end Size

/-- Temporarily invert exactly the controls requested to be zero. -/
def setup : List ι → (ι → Bool) → Word ι
  | [], _ => []
  | a::cs, pol =>
    if pol a then setup cs pol else .neg a :: setup cs pol

def signed (cs : List ι) (pol : ι → Bool) (t z : ι) : Word ι :=
  setup cs pol ++ compile cs t z ++ setup cs pol

omit [DecidableEq ι] in
theorem setup_size (cs : List ι) (pol : ι → Bool) :
    (setup cs pol).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons a cs ih =>
    cases h : pol a <;> simp only [setup, h, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

omit [DecidableEq ι] in
theorem setup_legal (cs : List ι) (pol : ι → Bool) : Legal cs (setup cs pol) := by
  induction cs with
  | nil => simp [setup, Legal]
  | cons a cs ih =>
    have h : Legal (a::cs) (setup cs pol) :=
      ih.enlarge (fun i hi => List.mem_cons_of_mem a hi)
    rw [setup]
    split
    · exact h
    · suffices Legal (a::cs) [.neg a] from this.append h
      simp [Legal, Gate.Valid, Gate.pins]

theorem setup_eq (cs : List ι) (pol : ι → Bool) (h : cs.Nodup)
    (x : State ι) (i : ι) :
    run (setup cs pol) x i = if i ∈ cs then x i == pol i else x i := by
  induction cs generalizing x with
  | nil => simp [setup, run]
  | cons a cs ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
    by_cases hi : i = a
    · subst i
      cases he : pol a <;> simp [setup, he, run, Gate.act, ih hs, ha]
    · cases he : pol a <;> simp [setup, he, run, Gate.act, ih hs, hi, flip_other hi]

theorem signed_legal (cs : List ι) (pol : ι → Bool) (t z : ι) (h : (t::z::cs).Nodup) :
    Legal (t::z::cs) (signed cs pol t z) := by
  have hu : Legal (t::z::cs) (setup cs pol) :=
    (setup_legal cs pol).enlarge (fun i hi =>
      List.mem_cons_of_mem t (List.mem_cons_of_mem z hi))
  exact (hu.append (compile_legal cs t z h)).append hu

theorem signed_valid (cs : List ι) (pol : ι → Bool) (t z : ι) (h : (t::z::cs).Nodup) :
    ∀ g ∈ signed cs pol t z, g.Valid :=
  fun g hg => (signed_legal cs pol t z h g hg).1

theorem signed_eq (cs : List ι) (pol : ι → Bool) (t z : ι) (h : (t::z::cs).Nodup)
    (x : State ι) (i : ι) :
    run (signed cs pol t z) x i =
      if i = t then x i ^^ cs.all (fun j => x j == pol j) else x i := by
  have hs := (List.nodup_cons.mp (List.nodup_cons.mp h).2).2
  have ht : t ∉ cs := fun ht => (List.nodup_cons.mp h).1 (List.mem_cons_of_mem z ht)
  have he : cs.all (run (setup cs pol) x) = cs.all (fun j => x j == pol j) := by
    apply all_agree
    intro j hj
    rw [setup_eq cs pol hs, ite_eq_left hj]
  rw [signed, run_append, run_append, setup_eq cs pol hs,
    compile_eq cs t z h, he, setup_eq cs pol hs]
  by_cases hit : i = t
  · subst i
    simp [ht]
  · by_cases hi : i ∈ cs
    · cases hx : x i <;> cases hp : pol i <;> simp [hit, hi]
    · simp [hit, hi]

omit [DecidableEq ι] in
theorem signed_pow (cs : List ι) (pol : ι → Bool) (t z : ι) (d : Nat)
    (h : cs.length ≤ 2^d+1) :
    (signed cs pol t z).length ≤ 4^d + 2*cs.length := by
  have hp := compile_pow cs t z d h
  have hs := setup_size cs pol
  rw [signed, List.length_append, List.length_append]
  omega

omit [DecidableEq ι] in
theorem signed_size (cs : List ι) (pol : ι → Bool) (t z : ι) :
    (signed cs pol t z).length ≤ 4 * cs.length^2 + 2*cs.length + 1 := by
  have hp := compile_size cs t z
  have hs := setup_size cs pol
  rw [signed, List.length_append, List.length_append]
  omega

theorem signed_restore (cs : List ι) (pol : ι → Bool) (t z : ι) (h : (t::z::cs).Nodup)
    (x : State ι) (i : ι) (hi : i ≠ t) :
    run (signed cs pol t z) x i = x i := by
  rw [signed_eq cs pol t z h, ite_eq_right hi]

theorem flip_twice (t : ι) (b : Bool) (x : State ι) : flip t b (flip t b x) = x := by
  funext i
  by_cases hi : i = t
  · subst i; simp
  · rw [flip_other hi, flip_other hi]

theorem Gate.involutive (g : Gate ι) (h : g.Valid) (x : State ι) : g.act (g.act x) = x := by
  cases g with
  | neg t => exact flip_twice _ _ _
  | cx a t =>
    have ha : a ≠ t := h
    simp only [Gate.act, flip_other ha, flip_twice]
  | ccx a b t =>
    change a ≠ b ∧ a ≠ t ∧ b ≠ t at h
    simp only [Gate.act, flip_other h.2.1, flip_other h.2.2, flip_twice]

theorem run_reverse (w : Word ι) (h : ∀ g ∈ w, g.Valid) (x : State ι) :
    run w.reverse (run w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [List.reverse_cons, run_append]
    change g.act (run w.reverse (run w (g.act x))) = x
    rw [ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    exact g.involutive (h g (by simp)) x

#print axioms four
#print axioms compile_eq
#print axioms compile_legal
#print axioms compile_valid
#print axioms compile_pow
#print axioms compile_pos
#print axioms compile_size
#print axioms signed_eq
#print axioms signed_legal
#print axioms signed_valid
#print axioms signed_restore
#print axioms signed_pow
#print axioms signed_size
#print axioms run_reverse

end ReturnFocus.Borrow
