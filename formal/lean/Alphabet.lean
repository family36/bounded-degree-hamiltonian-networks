import Locality

/-!
An explicit dictionary for the entire physical alphabet. Unused names,
including degenerate gates, need not occur in any compiled word.
The cover is obtained generically; no giant list is evaluated.
-/
namespace ReturnFocus.OpCodes
open ClockCycle
open ReturnFocus.Locality
open ReturnFocus.Bridge

def pin : Pin → Fin 67
  | .y k => ⟨k.val,by omega⟩
  | .lo => ⟨64,by decide⟩
  | .hi => ⟨65,by decide⟩
  | .head => ⟨66,by decide⟩

theorem pin_inj : Function.Injective pin := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp only [pin] at he <;> try rfl
  all_goals try omega
  congr 1
  exact Fin.ext he

def control : Option Port → Fin 65
  | none => ⟨64,by decide⟩
  | some k => ⟨k.val,by omega⟩

theorem control_inj : Function.Injective control := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp only [control] at he <;> try rfl
  all_goals try omega
  exact congrArg some (Fin.ext he)

def bit (b : Bool) : Fin 2 := ⟨b.toNat,by have := b.toNat_le; omega⟩

private theorem bit_inj {u v : Bool} (h : (bit u).val = (bit v).val) : u = v := by
  cases u <;> cases v <;> first | rfl | contradiction

private theorem num_inj {x y : State 6} (h : (num x).val = (num y).val) : x = y :=
  (binary_num x).symm.trans ((congrArg binary (Fin.ext h)).trans (binary_num y))

/-- The exchanged six-bit words are ordered here. No quotient by
    equal semantics is needed for distinct opcode names. -/
def heavy : Heavy → Fin 8201
  | .ringMirror b => ⟨(bit b).val, by omega⟩
  | .tapeMirror b => ⟨2 + (bit b).val, by omega⟩
  | .digitMirror b => ⟨4 + (bit b).val, by omega⟩
  | .digitSwap => ⟨6,by decide⟩
  | .rom => ⟨7,by decide⟩
  | .bulk => ⟨8,by decide⟩
  | .exchange b u v =>
    ⟨9 + 4096*(bit b).val + 64*(num u).val + (num v).val, by
      omega⟩

theorem heavy_inj : Function.Injective heavy := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp only [heavy] at he
  all_goals try rfl
  all_goals try omega
  all_goals
    congr 1 <;> first | apply bit_inj; omega | apply num_inj; omega

/-- A compact range for all raw names, with 67^3 prospective Toffoli
    gates and 65 × 8201 heavy names. These include unused operands. -/
def rank : Op → Fin 842939
  | .nop => ⟨0,by decide⟩
  | .ring => ⟨1,by decide⟩
  | .portEdge h => ⟨2 + h.val,by omega⟩
  | .flip u => ⟨66 + (pin u).val,by omega⟩
  | .cnot a u => ⟨133 + 67*(pin a).val + (pin u).val,by omega⟩
  | .swap a b => ⟨4622 + 67*(pin a).val + (pin b).val,by omega⟩
  | .toffoli a b u =>
    ⟨9111 + 4489*(pin a).val + 67*(pin b).val + (pin u).val,by omega⟩
  | .heavy g h => ⟨309874 + 8201*(control g).val + (heavy h).val,by omega⟩

theorem rank_inj : Function.Injective rank := by
  intro a b h
  have he := congrArg Fin.val h
  clear h
  cases a <;> cases b <;> simp only [rank] at he
  all_goals try rfl
  all_goals try omega
  all_goals
    congr 1 <;> first
    | apply pin_inj; omega
    | apply control_inj; omega
    | apply heavy_inj; omega
    | apply Fin.ext; omega

def tag (a : Op) : Fin (2^23) := (rank a).castLE (by decide)

theorem tag_inj : Function.Injective tag := by
  intro a b h
  have he := congrArg Fin.val h
  exact rank_inj (Fin.ext he)

/-! The enumeration argument is kept polymorphic in n to avoid
    normalizing a large finite range, even at proof-checking time. -/

section Enumerate
variable {α : Type} {n : Nat}

open Classical in
noncomputable def inverse? (f : α → Fin n) (i : Fin n) : Option α :=
  if h : ∃ a, f a = i then some h.choose else none

theorem inverse?_sound (f : α → Fin n) (i : Fin n) (a : α)
    (h : inverse? f i = some a) : f a = i := by
  unfold inverse? at h
  split at h
  next hx =>
    rw [← Option.some.inj h]
    exact hx.choose_spec
  next => contradiction

noncomputable def enumeration (f : α → Fin n) : List α :=
  (List.finRange n).filterMap (inverse? f)

theorem enumeration_cover {f : α → Fin n} (hf : Function.Injective f) (a : α) :
    a ∈ enumeration f := by
  apply List.mem_filterMap.mpr
  refine ⟨f a, List.mem_finRange _, ?_⟩
  unfold inverse?
  split
  next h => exact congrArg some (hf h.choose_spec)
  next h => exact (h ⟨a,rfl⟩).elim

theorem enumeration_nodup (f : α → Fin n) : (enumeration f).Nodup := by
  refine List.Pairwise.filterMap (R := fun i j => i ≠ j) (S := fun a b => a ≠ b)
    (inverse? f) ?_ (List.nodup_finRange n)
  intro i j hij a ha b hb he
  subst b
  exact hij ((inverse?_sound f i a ha).symm.trans (inverse?_sound f j a hb))

theorem enumeration_length (f : α → Fin n) : (enumeration f).length ≤ n := by
  exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_finRange)

end Enumerate

private theorem bit_count {n : Nat} (j : Fin (2^n)) : (Bridge.data j).length = n := by
  simp [Bridge.data]

private theorem certified {α : Type} {n c : Nat} {f : α → Fin n} {u : α → Fin (2^c)}
    (hf : Function.Injective f) (hu : Function.Injective u) :
    ∃ A : Alphabet α c, A.tag = (fun a => Bridge.data (u a)) ∧
      A.letters = enumeration f ∧ A.letters.Nodup ∧ A.letters.length ≤ n := by
  let A : Alphabet α c :=
    { letters := enumeration f
      cover := enumeration_cover hf
      tag := fun a => Bridge.data (u a)
      tlen := fun _ => bit_count _
      inj := fun _ _ h => hu (Bridge.data_inj h) }
  exact ⟨A,rfl,rfl,enumeration_nodup f,enumeration_length f⟩

/-- Kept opaque through the existence proof, so the kernel only needs
    the generic range proofs, never a concrete 842939-element reduction. -/
noncomputable def dictionary : Alphabet Op 23 :=
  (certified rank_inj tag_inj).choose

theorem dictionary_tag (a : Op) : dictionary.tag a = Bridge.data (tag a) :=
  congrFun (certified rank_inj tag_inj).choose_spec.1 a

theorem dictionary_letters : dictionary.letters = enumeration rank :=
  (certified rank_inj tag_inj).choose_spec.2.1

theorem dictionary_nodup : dictionary.letters.Nodup :=
  (certified rank_inj tag_inj).choose_spec.2.2.1

theorem dictionary_length : dictionary.letters.length ≤ 842939 :=
  (certified rank_inj tag_inj).choose_spec.2.2.2

/-! Instantiation. The dictionary contains all parameter combinations.
    For instance CNOT(a,a) would erase a bit. A compiler may impose
    'wellFormed' below inside its additional invariant, ignoring unused
    dictionary entries when simulating old letters. -/

def legal : Op → Prop
  | .cnot a u => a ≠ u
  | .swap a u => a ≠ u
  | .toffoli a b u => a ≠ b ∧ a ≠ u ∧ b ≠ u
  | _ => True

def wellFormed (V : Family Op) : Family Op := fun p r a {_} P =>
  (∀ i, legal (P.name i)) ∧
  (∀ i, P.name i = .ring ↔ i.val = 0) ∧ V p r a P

/-- Fix the meaning of every name to the concrete Op interpreter;
    V may restrict legal words, hierarchy history and decoder shape. -/
def canonical (V : Family Op) : Family Op := fun p r a {b} P =>
  (∃ (k : Nat) (sz : b = dim p k r) (t : Taps p k),
    P.act = (machine sz t (fun u : Op => u)).act) ∧ V p r a P

theorem canonical_rows (V : Family Op) : RowLaw (canonical V) := by
  intro p r a b P h
  obtain ⟨⟨k,sz,t,he⟩,_⟩ := h
  exact Locality.rows ⟨machine sz t (fun u : Op => u),he⟩

/-- Concrete alphabet and row bound supplied, not postulated.
    There are still two substantive unproved compiler laws. -/
theorem two_laws (V : Family Op) (C D : Nat) (hC : 1 ≤ C)
    (hb : BaseLaw C D 23 (canonical V))
    (hs : StepLaw dictionary D (canonical V)) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  Bridge.reduction dictionary (canonical V) C D hC hb hs (canonical_rows V)

#print axioms pin_inj
#print axioms control_inj
#print axioms heavy_inj
#print axioms rank_inj
#print axioms tag_inj
#print axioms dictionary
#print axioms dictionary_tag
#print axioms dictionary_letters
#print axioms dictionary_nodup
#print axioms dictionary_length
#print axioms canonical_rows
#check two_laws
#print axioms two_laws
end ReturnFocus.OpCodes
