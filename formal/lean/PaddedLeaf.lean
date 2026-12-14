import PinnedLeaf
import AlignedRoute
import SeedIndex
import SeedLower

/-! Fixed length hardware slots for named words of at most 2496 gates. -/
namespace ReturnFocus.PaddedLeaf
open Locality
open Invariant (Ordinary)
open SeedLower (hardware Hooks)
open Bridge (Dye)
open AlignedRoute (d)
variable {p r : Nat}

abbrev Gate (p r : Nat) := Borrow.Gate (Fin (Route.n p r))
abbrev Gates (p r : Nat) := Borrow.Word (Fin (Route.n p r))

def pad (U : Nat) (v : List Op) := v ++ List.replicate (U-v.length) Op.nop

theorem pad_length {U : Nat} {v : List Op} (h : v.length ≤ U) :
    (pad U v).length = U := by
  rw [pad,List.length_append,List.length_replicate,Nat.add_sub_of_le h]

theorem pad_read {U i : Nat} (v : List Op) (hi : i < U) :
    (pad U v)[i]? = some ((v[i]?).getD Op.nop) := by
  by_cases hv : i < v.length
  · rw [pad,List.getElem?_append_left hv,List.getElem?_eq_getElem hv]
    rfl
  · have he := Nat.le_of_not_gt hv
    rw [pad,List.getElem?_append_right he,List.getElem?_eq_none he,
      List.getElem?_replicate,ite_eq_left (by omega)]
    rfl

theorem pad_ord (U : Nat) (v : List Op) (h : ∀ g ∈ v, Ordinary g) :
    ∀ g ∈ pad U v, Ordinary g := by
  intro g hg
  rcases List.mem_append.mp hg with h'|h'
  · exact h g h'
  · have he := (List.mem_replicate.mp h').2
    subst g; exact ⟨(by intro e; cases e),True.intro⟩

theorem run_pad (p r U : Nat) (v : List Op) (β : Dye) (x : ClockCycle.State (Route.n p r)) :
    Assembler.run (hardware p r) β (pad U v) x = Assembler.run (hardware p r) β v x := by
  have idle (m : Nat) (y : ClockCycle.State (Route.n p r)) :
      Assembler.run (hardware p r) β (List.replicate m Op.nop) y = y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,Assembler.run,List.map_cons,Carry.runOps]
      have hi : hardware p r β Op.nop = id := PhysicalRing.nop _ _ _
      rw [hi]
      exact ih
  rw [pad,Assembler.run_append,idle]

theorem idle_run (p r U : Nat) (β : Dye) (x : ClockCycle.State (Route.n p r)) :
    Assembler.run (hardware p r) β (List.replicate U Op.nop) x = x := by
  have h := run_pad p r U [] β x
  simp only [pad,List.length_nil,Nat.sub_zero,List.nil_append] at h
  exact h

theorem idle_ord (U : Nat) : ∀ g ∈ List.replicate U Op.nop, Ordinary g := by
  intro g hg
  have he := (List.mem_replicate.mp hg).2
  subst g; exact ⟨(by intro e; cases e),True.intro⟩

theorem flat_ord {X : Type} (f : X → List Op) (l : List X)
    (h : ∀ v ∈ l, ∀ g ∈ f v, Ordinary g) : ∀ g ∈ l.flatMap f, Ordinary g := by
  intro g hg
  obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp hg
  exact h v hv g he


def leafWidth (p : Nat) := 2^12 * 2^(d p)

def render (p r : Nat) (w : Gates p r) :=
  pad (leafWidth p) (AlignedRoute.word p r w)

theorem render_length (hr : r < 10*3^p) (w : Gates p r) (hw : w.length ≤ 2496) :
    (render p r w).length = leafWidth p := by
  apply pad_length
  rw [AlignedRoute.word_size hr]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hw (by decide))

theorem render_ord (p r : Nat) (w : Gates p r) : ∀ g ∈ render p r w, Ordinary g :=
  pad_ord _ _ (AlignedRoute.word_ordinary p r w)

theorem render_ok (p r : Nat) (w : Gates p r) (hw : ∀ g ∈ w, g.Valid)
    (β : Dye) (x : ClockCycle.State (Route.n p r)) :
    Assembler.run (hardware p r) β (render p r w) (Route.π p r x) =
      Route.π p r (Borrow.run w x) := by
  rw [render,run_pad]
  change Assembler.run (machine (Route.sz p r) (Hooks p) id).act β _ _ = _
  rw [AlignedRoute.word_run]
  exact Route.word_translation p r (Hooks p) β w hw x

def opAt (p r : Nat) (w : Gates p r) (i j : Nat) : Op :=
  AlignedRoute.lookup p r w[i]? j

theorem render_read (hr : r < 10*3^p) (w : Gates p r)
    {i j : Nat} (hi : i < 2^12) (hj : j < 2^(d p)) :
    (render p r w)[i*2^(d p)+j]? = some (opAt p r w i j) := by
  rw [render,leafWidth,pad_read _ (SeedIndex.prior hj hi),opAt,AlignedRoute.word_at hr]
  rw [Nat.mul_comm i, Nat.add_comm (2^(d p)*i), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

#print axioms render_length
#print axioms render_ord
#print axioms render_ok
#print axioms render_read
end ReturnFocus.PaddedLeaf
