import Leaf
import Borrow

/- Each leaf of a three- or four-bit Guard compiler is executable using
   its two predicate wires and just ONE unknown additional port. -/
namespace ReturnFocus.Leaf
open ReturnFocus.Guard

variable {n : Nat} {α : Type}

def gates (e : Edge n) : Borrow.Word (Wire n) :=
  Borrow.signed (ctrls e) (initial e.point false) (some e.target) none

theorem gates_ok (e : Edge n) (x : Bits n) (d : Bool) :
    Borrow.run (gates e) (initial x d) = initial (e.step x) d := by
  funext i
  rw [gates,Borrow.signed_eq _ _ _ _ (controls_nodup e)]
  exact edge_local e x d i

theorem gates_valid (e : Edge n) : ∀ g ∈ gates e, g.Valid :=
  Borrow.signed_valid _ _ _ _ (controls_nodup e)

theorem gates_size (e : Edge n) (hn : n ≤ 6) : (gates e).length ≤ 26 := by
  have h := Borrow.signed_pow (ctrls e) (initial e.point false) (some e.target) none 2
    (by rw [controls_size]; omega)
  rw [controls_size] at h
  unfold gates; omega

def lower (w : List (Edge n)) := w.flatMap gates

theorem lower_ok (w : List (Edge n)) (x : Bits n) (d : Bool) :
    Borrow.run (lower w) (initial x d) = initial (play w x) d := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    rw [lower,List.flatMap_cons,Borrow.run_append,gates_ok,play]
    exact ih _

theorem lower_valid (w : List (Edge n)) : ∀ g ∈ lower w, g.Valid := by
  intro g h
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp h
  exact gates_valid e g he

theorem lower_size (w : List (Edge n)) (hn : n ≤ 6) :
    (lower w).length ≤ 26*w.length := by
  induction w with
  | nil => simp [lower]
  | cons e w ih =>
    have := gates_size e hn
    unfold lower at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

/-- Seven wires in total suffice for a four-bit operand, two predicate
    bits, and one arbitrary dirty bit. The only gates are NOT/CNOT/Toffoli. -/
theorem leaf_compiler (enc : α → Bits n) (hi : Function.Injective enc)
    (hn : n ≤ 4) (v : Frame α) (f : Pair → Bool) :
    ∃ w : Borrow.Word (Wire (n+2)),
      w.length ≤ 2496 ∧ (∀ g ∈ w, g.Valid) ∧
      ∀ (x : α) (t : Pair) (d : Bool), Borrow.run w (initial (pack (enc x) t) d) =
        initial (pack (enc (if f t then act v x else x)) t) d := by
  refine ⟨lower (gated enc v f),?_,lower_valid _,?_⟩
  · have ht := lower_size (gated enc v f) (by omega)
    have := gated_size enc v f
    omega
  · intro x t d
    rw [lower_ok,gated_ok enc hi]

def pairBits (q : Pair) : Bits 2 := fun i => if i.val = 0 then q.1 else q.2

theorem pairBits_inj : Function.Injective pairBits := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [pairBits] at h0 h1
  exact Prod.ext h0 h1

def four (q : Pair × Pair) := pack (pairBits q.1) q.2
def three (q : Pair × Bool) := pack (n:=1) (fun _ => q.2) q.1

theorem four_inj : Function.Injective four := by
  intro x y h
  obtain ⟨a,b⟩ := pack_inj.mp h
  exact Prod.ext (pairBits_inj a) b

theorem three_inj : Function.Injective three := by
  intro x y h
  obtain ⟨a,b⟩ := pack_inj.mp h
  exact Prod.ext b (congrFun a 0)

theorem carry_leaf (v : Frame (Pair × Bool)) (f : Pair → Bool) :
    ∃ w : Borrow.Word (Wire 5),
      w.length ≤ 2496 ∧ (∀ g ∈ w, g.Valid) ∧
      ∀ (x : Pair × Bool) (t : Pair) (d : Bool), Borrow.run w (initial (pack (three x) t) d) =
        initial (pack (three (if f t then act v x else x)) t) d :=
  leaf_compiler three three_inj (by decide) v f

theorem correction_leaf (v : Frame (Pair × Pair)) (f : Pair → Bool) :
    ∃ w : Borrow.Word (Wire 6),
      w.length ≤ 2496 ∧ (∀ g ∈ w, g.Valid) ∧
      ∀ (x : Pair × Pair) (t : Pair) (d : Bool), Borrow.run w (initial (pack (four x) t) d) =
        initial (pack (four (if f t then act v x else x)) t) d :=
  leaf_compiler four four_inj (by decide) v f

#print axioms gates_ok
#print axioms leaf_compiler
#print axioms carry_leaf
#print axioms correction_leaf
end ReturnFocus.Leaf
