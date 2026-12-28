import T12StageCore
import T12Reader
import T12Phase

namespace ReturnFocus.T12Stage
open ClockCycle Locality Assembler Bridge PhysicalRing
open Hierarchy (s)
open D300Cert (Piece branches out want)
open D300 (Root stageCost gates)
open scoped Classical
variable {p r a t T w : Nat}

/-- Every filtered piece uses the reader on the same physical coordinates. -/
theorem compiles (h : Root p a t T) (r : Nat) :
    Compiles a p r (19+U11Formula.g t) T
      (T12Reader.act a (Route.sz p r) (SeedLower.Hooks p)) := by
  intro e cert z
  exact T12Reader.compile_expr_tight a _ T h.long.1 e cert z (Route.sz p r) (SeedLower.Hooks p)

/-- Apply the common support proof to the very word whose product is full.
    The all-dye conclusion allows a fixed choice independent of the state. -/
theorem cycle (h : Root p a t T) (hr : r < 10*3^p)
    (l : List (Piece (s a))) (hread : ∀ u ∈ l, U11Formula.Reads (19+U11Formula.g t) u.2)
    (hout : ∀ x, out x l = want (fun _ => True)
      (fun z => D300Word.reader h.size hr (value (s a) z)) x)
    (hlen : stageCost a ((branches l).length *
      (2 * (2 + 8 * 4^(19+U11Formula.g t) * (2*T+1) + gates a))) ≤ 2^w)
    (_hw : w < s a) :
    Target.Realizable (3+(w+s a+(2*3^p+64+r))) (3+w+24) := by
  let sz := Route.sz p r
  let u := SeedLower.Hooks p
  let act := T12Reader.act a sz u
  obtain ⟨next,_,hf⟩ := full h hr l hread hout hlen act (fun _ _ => rfl) (compiles h r)
  let β : Dye := fun _ => false
  rw [← Reduction.width_eq p r,Nat.add_assoc w (s a) (Reduction.W p r)]
  exact T12Phase.split_bound (extend sz (s a)) (grow a u) (make w act (.inl .nop) next)
    (fun _ _ => rfl) (T12Reader.support a sz u) β (hf β)

#check T12Reader.compile_expr_tight
#check T12Reader.support
#check T12Phase.split_bound
#check compiles
#check full
#check cycle
#print axioms T12Reader.compile_expr_tight
#print axioms T12Reader.support
#print axioms T12Phase.split_bound
#print axioms compiles
#print axioms full
#print axioms cycle
end ReturnFocus.T12Stage
