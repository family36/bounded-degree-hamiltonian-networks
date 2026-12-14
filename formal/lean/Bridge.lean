import Wiring
import ClockCycle
import Hierarchy

/- The gluing theorem. It does not supply the geometric compiler.
   Its obligations are the conjugacy, exact simulation pointwise under
   each table extension, and the alphabet's one-letter row bounds. -/
namespace ReturnFocus.Bridge
open ClockCycle
open ReturnFocus.Wiring

abbrev Dye := Nat → Bool
abbrev Table := List Bool → List Bool → Bool
variable {Γ : Type} {s b t p c : Nat}

structure Alphabet (Γ : Type) (c : Nat) where
  letters : List Γ
  cover : ∀ a : Γ, a ∈ letters
  tag : Γ → List Bool
  tlen : ∀ a, (tag a).length = c
  inj : Function.Injective tag

/-- Word names are fixed, but letter actions may vary arbitrarily with color. -/
structure Word (Γ : Type) (s b : Nat) where
  name : Fin (2^s) → Γ
  act : Dye → Γ → State b → State b

def interp (P : Word Γ s b) (β : Dye) : Program s b := fun i => P.act β (P.name i)

def data (i : Fin (2^s)) := List.ofFn (binary i)

theorem data_inj {i j : Fin (2^s)} (h : data i = data j) : i = j := by
  have he : binary i = binary j := by
    funext z
    have hl : z.val < (data i).length := by simp [data]
    have hr : z.val < (data j).length := by simp [data]
    have hh : (data i)[z.val] = (data j)[z.val] := by simp only [h]
    simpa only [data, List.getElem_ofFn] using hh
  exact (num_binary i).symm.trans ((congrArg num he).trans (num_binary j))

def HasWord (A : Alphabet Γ c) (P : Word Γ s b) (β : Dye) : Prop :=
  ∀ i a, β (Wiring.address (data i ++ A.tag a)) = true ↔ P.name i = a

def Above (p c s : Nat) (β : Dye) (T : Table) : Prop :=
  ∀ x u : List Bool, s < x.length → u.length = c → x.length+c+1 ≤ p →
    β (Wiring.address (x ++ u)) = T x u

/-- The new stratum is lower than all old queried strata, and need not
    preserve the interpretations of the previously used letters. -/
theorem add_region {A : Alphabet Γ c} {P : Word Γ s b} (T : Table)
    (ht : t < s) (hp : s+c+1 ≤ p) :
    ∃ U : Table, ∀ β, Above p c t β U → Above p c s β T ∧ HasWord A P β := by
  classical
  let ok (x u : List Bool) := ∃ i, data i = x ∧ A.tag (P.name i) = u
  let U : Table := fun x u =>
    if x.length = s then (if ok x u then true else false) else T x u
  refine ⟨U, ?_⟩
  intro β h
  constructor
  · intro x u hx hu hpx
    rw [h x u (by omega) hu hpx]
    simp [U, Nat.ne_of_gt hx]
  · intro i a
    have hl : (data i).length = s := by simp [data]
    rw [h _ _ (by omega) (A.tlen a) (by omega)]
    simp only [U, hl, ↓reduceIte]
    split
    next hh =>
      obtain ⟨j,hj,he⟩ := hh
      obtain rfl := data_inj hj
      exact ⟨fun _ => A.inj he, fun _ => rfl⟩
    next hh =>
      exact ⟨by simp, fun he => (hh ⟨i,rfl,congrArg A.tag he⟩).elim⟩

/-- Precise remaining obligations: a base product and exact per-stage
    equalities.  No cycle, final support or globally consistent color is
    assumed here.  The selector-free stage covers the formula decoder. -/
inductive Compiled (A : Alphabet Γ c) (p : Nat) :
    {s b : Nat} → Word Γ s b → Prop
  | base {s b : Nat} (P : Word Γ s b)
      (enc dec : State b → State b)
      (h1 : ∀ x, dec (enc x) = x) (h2 : ∀ x, enc (dec x) = x)
      (correct : ∀ β y, eval (interp P β) y = enc (increment b (dec y))) :
      Compiled A p P
  | formula {s b t : Nat} (P : Word Γ s b) (Q : Word Γ t (s+b))
      (prev : Compiled A p P) (shorter : t < s)
      (correct : ∀ β, Implements (interp P β) (interp Q β)) : Compiled A p Q
  | rom {s b t : Nat} (P : Word Γ s b) (Q : Word Γ t (s+b))
      (prev : Compiled A p P) (shorter : t < s) (fits : s+c+1 ≤ p)
      (correct : ∀ β, HasWord A P β → Implements (interp P β) (interp Q β)) :
      Compiled A p Q

theorem extension {A : Alphabet Γ c} {P : Word Γ s b} (h : Compiled A p P) :
    ∃ T : Table, ∀ β, Above p c s β T → Tower (interp P β) := by
  induction h with
  | base P enc dec h1 h2 correct =>
    exact ⟨fun _ _ => false, fun β _ =>
      .base _ enc dec h1 h2 (correct β)⟩
  | formula P Q _ hs correct ih =>
    obtain ⟨T,hT⟩ := ih
    exact ⟨T,fun β hβ => .more _ _
      (hT β (fun x u hx => hβ x u (Nat.lt_trans hs hx))) (correct β)⟩
  | rom P Q _ hs hf correct ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := add_region (A:=A) (P:=P) T hs hf
    refine ⟨U, ?_⟩
    intro β hβ
    obtain ⟨hold,hnew⟩ := hU β hβ
    exact .more _ _ (hT β hold) (correct β hnew)

def Rows (P : Word Γ s b) : Prop :=
  ∀ β a i, ∃ l : List (Fin b), l.length ≤ 24 ∧ Depends (fun x => P.act β a x i) l

def Degree {n : Nat} (f : State n → State n) (d : Nat) : Prop :=
  ∀ i, ∃ l : List (Fin n), l.length ≤ d ∧ Depends (fun x => f x i) l

theorem degree (A : Alphabet Γ c) (P : Word Γ s b) (hp : Rows P) (β : Dye) :
    Degree (net (interp P β)) (s + A.letters.length * 24) := by
  let clock := (List.finRange s).map (Fin.castAdd b)
  have len : clock.length = s := by simp [clock]
  have clockEq (x y : State (s+b)) (h : ∀ i ∈ clock, x i = y i) :
      (unpack (s:=s) (b:=b) x).1 = (unpack (s:=s) (b:=b) y).1 := by
    apply congrArg num
    funext i
    exact h _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
  intro j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨clock, by omega, ?_⟩
    intro x y h
    simp only [net, pack, step, Fin.addCases_left, clockEq x y h]
  | right j =>
    let w := fun a => (hp β a j).choose
    let w' := fun a => (w a).map (Fin.natAdd s)
    let pick := fun x : State (s+b) => P.name (unpack (s:=s) (b:=b) x).1
    let row := fun a (x : State (s+b)) => P.act β a (unpack (s:=s) (b:=b) x).2 j
    have hw (a) : (w' a).length ≤ 24 := by
      rw [show w' a = (w a).map (Fin.natAdd s) from rfl, List.length_map]
      exact (hp β a j).choose_spec.1
    have hr (a) : Depends (row a) (w' a) := by
      intro x y h
      exact (hp β a j).choose_spec.2 _ _ (fun i hi =>
        h _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    have hs := physical_row A.letters clock w' pick row (fun x => A.cover _)
      (fun x y h => congrArg P.name (clockEq x y h)) hr hw
    rw [len] at hs
    simpa only [net, pack, step, Fin.addCases_right, interp, row, pick] using hs

/-- A single coloring, simultaneously valid at every level, yields a
    bounded-support full physical orbit, conditional on the specified
    base and compiler equations plus entry-level local support. -/
theorem glue {A : Alphabet Γ c} {P : Word Γ s b} (hc : Compiled A p P) (hr : Rows P) :
    ∃ β : Dye, (∀ i, 3^p ≤ i → β i = false) ∧
      Full (net (interp P β)) (2^(s+b)) ∧
      Degree (net (interp P β)) (s + A.letters.length * 24) := by
  obtain ⟨T,hT⟩ := extension hc
  obtain ⟨β,hf,hβ⟩ := common_color p c T
  have ht := hT β (fun x u _ => hβ x u)
  exact ⟨β,hf,net_full _ ht.good,degree A P hr β⟩


/-- What remains to construct: a *local* source of words and a *one-step*
    transformation, with their actual expansion and support estimates.
    Validity is indexed by the ring size, suffix length, and current exponent,
    and may record the old wiring, but does not imply a cycle by definition. -/
def Family (Γ : Type) := (p r a : Nat) → {b : Nat} → Word Γ (Hierarchy.s a) b → Prop

def BaseLaw (C D : Nat) (c : Nat) (V : Family Γ) :=
  ∀ p r a, Hierarchy.lower C D c ≤ p → C*p ≤ Hierarchy.s a →
    2*Hierarchy.threshold D < a → r < 10*3^p → 10*3^p < 16*(2*3^p/3-64) →
    ∃ P : Word Γ (Hierarchy.s a) (2*3^p+64+r),
      V p r a P ∧ ∃ enc dec : State (2*3^p+64+r) → State (2*3^p+64+r),
        (∀ x, dec (enc x) = x) ∧ (∀ x, enc (dec x) = x) ∧
         ∀ β y, eval (interp P β) y = enc (increment _ (dec y))

/-- The next word may use arbitrary identity padding. For a first-level
    formula test it is independent of any table; for the ROM it suffices
    to assume the current symbol table and not its older interpretations. -/
def StepLaw (A : Alphabet Γ c) (D : Nat) (V : Family Γ) :=
  ∀ p r a b (P : Word Γ (Hierarchy.s a) b), V p r a P →
    2*Hierarchy.threshold D ≤ a → 2*a+5 ≤ p → Hierarchy.s (a/2)+c+1 ≤ p →
    Hierarchy.budget D a ≤ 2^(Hierarchy.s (a/2)) →
    ∃ Q : Word Γ (Hierarchy.s (a/2)) (Hierarchy.s a + b),
      V p r (a/2) Q ∧
      ((∀ β, Implements (interp P β) (interp Q β)) ∨
      (Hierarchy.s a+c+1 ≤ p ∧ ∀ β, HasWord A P β → Implements (interp P β) (interp Q β)))

def RowLaw (V : Family Γ) := ∀ p r a b (P : Word Γ (Hierarchy.s a) b), V p r a P → Rows P

def Outcome (n d : Nat) :=
  ∃ f : State n → State n, Full f (2^n) ∧ Degree f d

theorem finish {A : Alphabet Γ c} {V : Family Γ} {r a D : Nat} {l : List Nat}
    (hs : StepLaw A D V) (hr : RowLaw V)
    (ht : Hierarchy.Schedule D p c a l)
    {P : Word Γ (Hierarchy.s a) b} (hv : V p r a P) (hc : Compiled A p P) :
    Outcome ((l.map Hierarchy.s).sum + b) (Hierarchy.s (2*Hierarchy.threshold D) +
      A.letters.length*24) := by
  induction ht generalizing b with
  | stop a _ hi =>
    obtain ⟨β,_,hf,hd⟩ := glue hc (hr _ _ _ _ _ hv)
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    refine ⟨_,hf,?_⟩
    intro i
    obtain ⟨w,hw,he⟩ := hd i
    have hh : Hierarchy.s a ≤ Hierarchy.s (2*Hierarchy.threshold D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hi))
    exact ⟨w,by omega,he⟩
  | step a tail large per region cost _ ih =>
    obtain ⟨Q,hq,he⟩ := hs _ _ _ _ _ hv large per region cost
    have hlt : Hierarchy.s (a/2) < Hierarchy.s a := by
      have ha : 0 < a := by unfold Hierarchy.threshold at large; omega
      have h := Hierarchy.next_small ha
      have hpos : 0 < Hierarchy.s a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      omega
    have hq' : Compiled A p Q := by
      rcases he with h|⟨hf,h⟩
      · exact .formula _ _ hc hlt h
      · exact .rom _ _ hc hlt hf h
    have hx := ih hq hq'
    rw [List.map_cons, List.sum_cons, Nat.add_comm (Hierarchy.s a), Nat.add_assoc]
    exact hx

/-- Conditional implication only.  NOT a Lean solution of the conjecture:
    no instance of the three local laws is constructed by this module. -/
theorem reduction (A : Alphabet Γ c) (V : Family Γ) (C D : Nat) (hC : 1 ≤ C)
    (hb : BaseLaw C D c V) (hs : StepLaw A D V) (hr : RowLaw V) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d := by
  let n₀ := 4 * 3^(Hierarchy.lower C D c)
  let d₀ := Hierarchy.s (2*Hierarchy.threshold D) + A.letters.length*24
  refine ⟨max n₀ d₀, ?_⟩
  intro n
  by_cases hn : n₀ ≤ n
  · obtain ⟨p,a,l,r,hp,_,_,hc,ha,ht,_,_,hsize,hr1,hr2⟩ :=
      Hierarchy.all_dimensions C D c n hC hn
    obtain ⟨P,hv,enc,dec,h₁,h₂,he⟩ := hb p r a hp hc ha hr1 hr2
    have hu := finish hs hr ht hv (.base P enc dec h₁ h₂ he)
    have heq : (l.map Hierarchy.s).sum + (2 * 3^p + 64 + r) = n := by omega
    rw [heq] at hu
    obtain ⟨f,hf,hd⟩ := hu
    refine ⟨f,hf,?_⟩
    intro i
    obtain ⟨w,hw,hw'⟩ := hd i
    exact ⟨w,Nat.le_trans hw (Nat.le_max_right _ _),hw'⟩
  · refine ⟨increment n,increment_full n,?_⟩
    intro i
    refine ⟨List.finRange n,by rw [List.length_finRange]; omega, ?_⟩
    intro x y he
    have hx : x = y := funext (fun j => he j (List.mem_finRange j))
    rw [hx]

#check reduction
#print axioms finish
#print axioms reduction

#print axioms add_region
#print axioms extension
#print axioms degree
#print axioms glue
end ReturnFocus.Bridge
