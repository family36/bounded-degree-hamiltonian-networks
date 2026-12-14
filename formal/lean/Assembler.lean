import Bridge
import Carry

/- Staging the proof obligations. A finite list of symbolic instructions
   is executed in chronological order, then padded by idle symbols.
   This file proves the assembly equations; it does not synthesize the
   geometric macro-expansions for the designated physical alphabet. -/
namespace ReturnFocus.Assembler
open ClockCycle
open ReturnFocus.Bridge
variable {Γ : Type} {n s b t c p r a C D : Nat}
abbrev Act (Γ : Type) (b : Nat) := Dye → Γ → State b → State b

def run (act : Act Γ b) (β : Dye) (w : List Γ) := Carry.runOps (w.map (act β))
def make (t : Nat) (act : Act Γ b) (idle : Γ) (w : List Γ) : Word Γ t b :=
  ⟨fun i => w[i.val]?.getD idle,act⟩

theorem run_append (act : Act Γ b) (β : Dye) (u w : List Γ) (x : State b) :
    run act β (u++w) x = run act β w (run act β u x) := by
  simp only [run,List.map_append,Carry.runOps_append]

theorem padding (act : Act Γ b) (β : Dye) (idle : Γ) (hi : act β idle = id)
    (w : List Γ) (hw : w.length ≤ 2^t) (x : State b) :
    eval (interp (make t act idle w) β) x = run act β w x := by
  have h : interp (make t act idle w) β = Carry.indexed t (w.map (act β)) := by
    funext i
    simp only [interp,make,Carry.indexed,List.getElem?_map]
    cases w[i.val]? <;> simp [hi]
  rw [h]
  exact Carry.eval_indexed _ _ (by simpa using hw) x

/-- A selected letter is implemented on arbitrary data and must restore
    the entire new clock at the block boundary. The exceptional block
    may use a different method from the ordinary blocks. -/
def Selected [DecidableEq Γ] (P : Word Γ s b) (act : Act Γ (s+b))
    (pieces : Γ → List Γ) (β : Dye) (a : Γ) : Prop :=
  ∀ i y, run act β (pieces a) (pack (i,y)) =
    pack (i,if P.name i = a then P.act β a y else y)

theorem single [DecidableEq Γ] {P : Word Γ s b} {act : Act Γ (s+b)} {pieces : Γ → List Γ}
    {β : Dye} (l : List Γ) (hl : l.Nodup) (h : ∀ a ∈ l, Selected P act pieces β a)
    (i : Fin (2^s)) (y : State b) :
    run act β (l.flatMap pieces) (pack (i,y)) =
      pack (i,if P.name i ∈ l then interp P β i y else y) := by
  induction l generalizing y with
  | nil => simp [run,Carry.runOps]
  | cons a l ih =>
    have hu := (List.nodup_cons.mp hl).1
    have hv := (List.nodup_cons.mp hl).2
    have hx := h a List.mem_cons_self
    have hz : ∀ a ∈ l, Selected P act pieces β a := fun _ hm => h _ (List.mem_cons_of_mem _ hm)
    rw [List.flatMap_cons,run_append,hx,ih hv hz]
    by_cases he : P.name i = a
    · simp [interp,he,hu]
    · simp [he]

def body (l : List Γ) (pieces : Γ → List Γ) (inc : List Γ) := l.flatMap pieces ++ inc

def Count (l : List Γ) (pieces : Γ → List Γ) (inc : List Γ) (budget : Nat) : Prop :=
  (l.map (fun a => (pieces a).length)).sum + inc.length ≤ budget

theorem size_body (l : List Γ) (pieces : Γ → List Γ) (inc : List Γ) (budget : Nat)
    (h : Count l pieces inc budget) : (body l pieces inc).length ≤ budget := by
  simpa [Count,body,List.length_flatMap] using h

def Pulses [DecidableEq Γ] (P : Word Γ s b) (act : Act Γ (s+b)) (l : List Γ)
    (pieces : Γ → List Γ) (inc : List Γ) (β : Dye) : Prop :=
  (∀ a ∈ l, Selected P act pieces β a) ∧
  ∀ (i : Fin (2^s)) (y : State b),
    run act β inc (pack (i,y)) = pack (tick (Nat.two_pow_pos s) i,y)

theorem assemble [DecidableEq Γ]
    (P : Word Γ s b) (act : Act Γ (s+b)) (idle : Γ) (l : List Γ)
    (pieces : Γ → List Γ) (inc : List Γ)
    (hl : l.Nodup) (hcover : ∀ i, P.name i ∈ l)
    (hn : (body l pieces inc).length ≤ 2^t)
    (β : Dye) (hi : act β idle = id) (h : Pulses P act l pieces inc β) :
    Implements (interp P β) (interp (make t act idle (body l pieces inc)) β) := by
  intro x
  rw [padding act β idle hi _ hn]
  have rep : ∀ i y, run act β (body l pieces inc) (pack (i,y)) =
      net (interp P β) (pack (i,y)) := by
    intro i y
    rw [body,run_append,single l hl h.1,ite_eq_left (hcover i),h.2]
    rw [net,unpack_pack]
    rfl
  have he := rep (unpack (s:=s) (b:=b) x).1 (unpack (s:=s) (b:=b) x).2
  change run act β (body l pieces inc) (pack (unpack (s:=s) (b:=b) x)) =
    net (interp P β) (pack (unpack (s:=s) (b:=b) x)) at he
  rwa [pack_unpack] at he

/-- A separate condition for the symbolic code's shape; the three input
    equations concern only an idle letter, one old opcode or increment.
    A body does not need to be executed to define its code. -/
def PlanLaw [DecidableEq Γ] (A : Alphabet Γ c) (D : Nat) (V : Family Γ) :=
  ∀ p r a b (P : Word Γ (Hierarchy.s a) b), V p r a P →
    2*Hierarchy.threshold D ≤ a → 2*a+5 ≤ p → Hierarchy.s (a/2)+c+1 ≤ p →
    ∃ (act : Act Γ (Hierarchy.s a+b)) (idle : Γ) (l : List Γ)
      (pieces : Γ → List Γ) (inc : List Γ),
      l.Nodup ∧ (∀ i, P.name i ∈ l) ∧ (∀ β, act β idle = id) ∧
      Count l pieces inc (Hierarchy.budget D a) ∧
      V p r (a/2) (make (Hierarchy.s (a/2)) act idle (body l pieces inc)) ∧
      ((∀ β, Pulses P act l pieces inc β) ∨
        (Hierarchy.s a+c+1 ≤ p ∧ ∀ β, HasWord A P β → Pulses P act l pieces inc β))

theorem plan_step [DecidableEq Γ] {A : Alphabet Γ c} {V : Family Γ}
    (hp : PlanLaw A D V) : StepLaw A D V := by
  intro p r a b P hv ha hper hroom hlen
  obtain ⟨act,idle,l,pieces,inc,hl,hc,hi,hk,v,h⟩ := hp p r a b P hv ha hper hroom
  have hx := Nat.le_trans (size_body l pieces inc _ hk) hlen
  refine ⟨_,v,?_⟩
  rcases h with h|⟨hfit,h⟩
  · exact .inl (fun β => assemble P act idle l pieces inc hl hc hx β (hi β) (h β))
  · exact .inr ⟨hfit, fun β he =>
      assemble P act idle l pieces inc hl hc hx β (hi β) (h β he)⟩


/-- Initial macros: one physical special instruction, post-correction,
    the correction/carry leaves, and the cyclically moved pre-correction. -/
inductive Macro (k m : Nat)
  | ring | after | leaf (l : Carry.Leaf k m) | before

variable {k m : Nat}
def Macro.eval (a : Carry.Assign k m) : Macro k m →
    State (Carry.size k m) → State (Carry.size k m)
  | .ring => Carry.wires a Ring.R
  | .after => Carry.wires a Ring.after
  | .leaf l => l.act
  | .before => Carry.enc a

def base (w : List (Carry.Leaf k m)) : List (Macro k m) :=
  .ring :: .after :: (w.map Macro.leaf ++ [.before])

theorem base_eq (a : Carry.Assign k m) (w : List (Carry.Leaf k m)) :
    (base w).map (Macro.eval a) = Carry.schedule a w := by
  simp only [base,List.map_cons,List.map_append,List.map_map,List.map_nil,Carry.schedule]
  rfl

/-- An operand permutation is allowed between the physical byte layout
    and the significance order of the counter. It is a relabeling, not an
    initialized register bank. -/
theorem expand (a : Carry.Assign k m)
    (act : Act Γ (Carry.size k m)) (β : Dye)
    (emit : Macro k m → List Γ)
    (π : State (Carry.size k m) → State (Carry.size k m))
    (l : List (Macro k m))
    (he : ∀ g ∈ l, ∀ x, run act β (emit g) (π x) = π (Macro.eval a g x))
    (x : State (Carry.size k m)) :
    run act β (l.flatMap emit) (π x) = π (Carry.runOps (l.map (Macro.eval a)) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons,run_append,he g List.mem_cons_self,
      List.map_cons,Carry.runOps]
    exact ih (fun u hu => he u (List.mem_cons_of_mem _ hu)) _

/-- The base product equation for physical code follows from realizing
    each macro where it occurs and from the two separate padding bounds. -/
theorem assemble_seed (a : Carry.Assign k m) (w : List (Carry.Leaf k m))
    (act : Act Γ (Carry.size k m)) (idle : Γ)
    (emit : Macro k m → List Γ) (π ρ : State (Carry.size k m) → State (Carry.size k m))
    (hπ : ∀ x, ρ (π x) = x) (hρ : ∀ x, π (ρ x) = x)
    (h1 : (Carry.schedule a w).length ≤ 2^s)
    (h2 : ((base w).flatMap emit).length ≤ 2^s)
    (hi : ∀ β, act β idle = id)
    (hm : ∀ x, eval (Carry.indexed s (Carry.schedule a w)) x =
      Carry.enc a (increment _ (Carry.dec a x)))
    (he : ∀ β g, g ∈ base w → ∀ x, run act β (emit g) (π x) = π (Macro.eval a g x)) :
    ∃ enc dec : State (Carry.size k m) → State (Carry.size k m),
      (∀ x, dec (enc x) = x) ∧ (∀ x, enc (dec x) = x) ∧
      ∀ β y, eval (interp (make s act idle ((base w).flatMap emit)) β) y =
        enc (increment _ (dec y)) := by
  refine ⟨π ∘ Carry.enc a,Carry.dec a ∘ ρ,?_,?_,?_⟩
  · intro x; simp only [Function.comp_apply,hπ,Carry.dec_enc]
  · intro x; simp only [Function.comp_apply,Carry.enc_dec,hρ]
  · intro β y
    have hx := expand a act β emit π (base w) (he β) (ρ y)
    rw [hρ,base_eq,← Carry.eval_indexed _ _ h1,hm] at hx
    rw [padding _ _ _ (hi β) _ h2]
    exact hx

#print axioms base_eq
#print axioms assemble_seed

#print axioms padding
#print axioms single
#print axioms assemble
#print axioms plan_step
end ReturnFocus.Assembler
