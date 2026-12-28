import ShearGate

/-!
An ordered pair of prefix tests. Each test is evaluated on the current
vector. The second shear reverses the sign of the first.
-/
namespace ReturnFocus.U11Cut
open BeforeAfter
open ShearGate (positive rev positive_same)

variable {n : Nat}

structure Job (n : Nat) where
  lo : Nat
  hi : Nat
  g : Shear n

def Job.act (i : Job n) (x : Vec n) : Vec n :=
  positive i.hi (rev i.g) (positive i.lo i.g x)

theorem Job.same (i : Job n) (x : Vec n) : Same (i.act x) x :=
  fun j => (positive_same i.hi (rev i.g) _ j).trans (positive_same i.lo i.g x j)

def play : List (Job n) → Vec n → Vec n
  | [], x => x
  | i :: is, x => play is (i.act x)

theorem play_same (l : List (Job n)) (x : Vec n) : Same (play l x) x := by
  induction l generalizing x with
  | nil => exact fun _ => rfl
  | cons i l ih => exact fun j => (ih _ j).trans (i.same x j)

theorem play_append (l r : List (Job n)) (x : Vec n) :
    play (l ++ r) x = play r (play l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, play, play, ih]

#check Job.act
#check Job.same
#check play
#check play_same
#check play_append
#print axioms Job.act
#print axioms Job.same
#print axioms play
#print axioms play_same
#print axioms play_append
end ReturnFocus.U11Cut
