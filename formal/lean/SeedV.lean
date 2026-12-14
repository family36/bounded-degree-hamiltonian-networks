import SeedLeaf
import PaddedLeaf

/- The actual physical carry-leaf implementation, independently of how the
   top-level cuts are laid out. Each leaf occupies exactly 2^(2*p+21) slots. -/
namespace ReturnFocus.SeedV
open SeedLower PaddedLeaf Locality
variable {p r E : Nat}

theorem enough (p r : Nat) : 7 ≤ Route.n p r := by
  unfold Route.n Carry.size Carry.rest
  omega

def raw (p r : Nat) (l : Task p r) : Gates p r :=
  SeedLeaf.word (enough p r) l

def v (p r : Nat) (l : Task p r) : List Op := render p r (raw p r l)

theorem width_two (p : Nat) : leafWidth p = 2^(2*p+21) := by
  rw [leafWidth,AlignedRoute.d,← Nat.pow_add]
  congr 1
  omega

theorem length (hr : r < 10*3^p) (l : Task p r) :
    (v p r l).length = leafWidth p :=
  render_length hr _ (SeedLeaf.word_length (enough p r) l)

theorem terms (hr : r < 10*3^p) (hp : 21 ≤ p) (hE : 3 ≤ E) :
    Terms E p r (v p r) := by
  intro l
  refine ⟨?_,render_ord p r _,fun β x => ?_⟩
  · rw [length hr,width_two]
    have := Nat.mul_le_mul_right p hE
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [v,raw,render_ok p r _ (SeedLeaf.word_valid (enough p r) l),SeedLeaf.word_ok]

theorem read (hr : r < 10*3^p) (l : Task p r) {i j : Nat}
    (hi : i < 2^12) (hj : j < 2^(AlignedRoute.d p)) :
    (v p r l)[i * 2^(AlignedRoute.d p)+j]? =
      some (AlignedRoute.lookup p r ((raw p r l)[i]?) j) :=
  render_read hr (raw p r l) hi hj

#print axioms width_two
#print axioms length
#print axioms terms
#print axioms read
end ReturnFocus.SeedV
