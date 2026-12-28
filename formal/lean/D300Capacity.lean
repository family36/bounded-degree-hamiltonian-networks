import Hierarchy

/- Integer capacity estimates for the six-region word.
   The least covering powers are parameters with an explicit specification. -/
namespace ReturnFocus.D300
open ReturnFocus.Hierarchy
variable {p a t T n : Nat}

def scanWidth (p : Nat) := (7*p+3)/4 + 10

def LeastPow (n t : Nat) := n ≤ 2^t ∧ ∀ u, n ≤ 2^u → t ≤ u

theorem leastPow (n : Nat) : ∃ t, LeastPow n t := by
  suffices H : ∀ v : Nat, n ≤ 2^v → ∃ t, LeastPow n t from H n (Nat.le_of_lt (linear n))
  intro v
  induction v with
  | zero => exact fun h => ⟨0,h,fun u _ => Nat.zero_le u⟩
  | succ v ih =>
    intro h
    by_cases h' : n ≤ 2^v
    · exact ih h'
    refine ⟨v+1,h,?_⟩
    intro u hu
    by_cases huv : u ≤ v
    · exact (h' (Nat.le_trans hu (Nat.pow_le_pow_right (by decide) huv))).elim
    omega

structure Root (p a t T : Nat) : Prop where
  size : 20 ≤ p
  lower : 32*p ≤ s a
  upper : s a < 96*p
  short : LeastPow (scanWidth p) t
  long : LeastPow (s a) T

theorem root (hp : 20 ≤ p) : ∃ a t T, Root p a t T := by
  obtain ⟨b,hb,hb'⟩ := sandwich (B:=2) (N:=32*p-1) (by decide) (by omega)
  obtain ⟨t,ht⟩ := leastPow (scanWidth p)
  obtain ⟨T,hT⟩ := leastPow (s (b+1))
  exact ⟨b+1,t,T,hp,by unfold s; omega,by unfold s; rw [Nat.pow_succ]; omega,ht,hT⟩

theorem Root.bounds (h : Root p a t T) :
    6 ≤ a ∧ 2*a+5 ≤ p ∧ t ≤ T ∧ T ≤ 2*a+1 ∧ T ≤ t+6 := by
  obtain ⟨hp,hl,hu,ht,hT⟩ := h
  have ha : 6 ≤ a := by
    by_cases h : a ≤ 5
    · have hv := Nat.pow_le_pow_right (by decide : 0 < 3) h
      unfold s at hl
      omega
    omega
  have period : 2*a+5 ≤ p := by
    by_cases h6 : a = 6
    · omega
    have scale : ∀ i : Nat, 7 ≤ i → 48*(2*i+5) ≤ 3^i := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro h7
        by_cases h : i+1 = 7
        · rw [h]; decide
        specialize ih (by omega)
        rw [Nat.pow_succ]
        omega
    have := scale a (by omega)
    unfold s at hu
    omega
  refine ⟨ha,period,ht.2 _ ?_,hT.2 _ (clock_bits a),hT.2 _ ?_⟩
  · have := hT.1
    unfold scanWidth
    omega
  · have := ht.1
    unfold scanWidth at this
    rw [Nat.pow_add]
    omega

def gates (a : Nat) := 2^19 * (s a)^3
def query (a t : Nat) := 336 * (4*s a+1) * 4^(19+4*t)
def headCost (a : Nat) := 1 + 2^37 * (s a)^7
def incCost (a : Nat) := 2^7 * (s a)^4
def romQuery (a : Nat) := 2^20 * (s a)^2
def stageCost (a u : Nat) := headCost a + u + incCost a
def initialCost (a t : Nat) := stageCost a (2^55 * (query a t + gates a))
def tableCost (a : Nat) := stageCost a (842939 * (2 * (romQuery a + gates a)))

theorem positive (a : Nat) : 1 ≤ s a :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem table_cost (a : Nat) : tableCost a ≤ 2^44 * (s a)^7 := by
  have h2 := Nat.pow_le_pow_right (positive a) (by decide : 2 ≤ 7)
  have h3 := Nat.pow_le_pow_right (positive a) (by decide : 3 ≤ 7)
  have h4 := Nat.pow_le_pow_right (positive a) (by decide : 4 ≤ 7)
  have hp : 0 < (s a)^7 := Nat.pow_pos (positive a)
  unfold tableCost stageCost headCost incCost romQuery gates
  omega

theorem table_exp (a : Nat) : tableCost a ≤ 2^(44+7*(2*a+1)) := by
  apply Nat.le_trans (table_cost a)
  rw [Nat.pow_add, Nat.mul_comm 7, Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (clock_bits a) 7)

theorem table_room (ha : 5 ≤ a) : 44+7*(2*a+1) ≤ s (a-1) := by
  induction a with
  | zero => omega
  | succ i ih =>
    by_cases h : i+1 = 5
    · rw [h]; decide
    specialize ih (by omega)
    have e : s (i+1-1) = 3*s (i-1) := by
      unfold s
      rw [show i+1-1 = i-1+1 by omega,Nat.pow_succ]
      omega
    omega

private theorem term (hT : s a ≤ 2^T) (c d e : Nat) (h : c+T*d ≤ e) :
    2^c * (s a)^d ≤ 2^e := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT d))
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem initial_cost (h : Root p a t T) :
    initialCost a t ≤ 2^(105+T+8*t) := by
  have hT := h.long.1
  have hT' := h.bounds.2.2.2.2
  have hd : 336 * (4*s a+1) ≤ 2^(11+T) := by
    rw [Nat.pow_add]
    have := positive a
    omega
  have q : 2^55 * query a t ≤ 2^(104+T+8*t) := by
    apply Nat.le_trans (Nat.mul_le_mul_left (2^55) (Nat.mul_le_mul_right (4^(19+4*t)) hd))
    rw [show 4^(19+4*t) = (2^2)^(19+4*t) by rfl,← Nat.pow_mul,
      ← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let e := 102+T+8*t
  have h7 := term hT 37 7 e (by unfold e; omega)
  have h4 := term hT 7 4 e (by unfold e; omega)
  have h3 : 2^55 * gates a ≤ 2^e := by
    unfold gates
    rw [← Nat.mul_assoc,← Nat.pow_add]
    exact term hT _ _ e (by unfold e; omega)
  have hp : 1 ≤ 2^e := Nat.two_pow_pos _
  have eq : 2^(104+T+8*t) = 2^e*4 := by
    rw [show 104+T+8*t = e+2 by unfold e; omega,Nat.pow_add]
  have eq' : 2^(105+T+8*t) = 2^(104+T+8*t)*2 := by
    rw [show 105+T+8*t = 104+T+8*t+1 by omega,Nat.pow_succ]
  unfold initialCost stageCost headCost incCost
  rw [Nat.mul_add (2^55)]
  omega

theorem short_room (h : Root p a t T) (hp : p < 510) :
    initialCost a t ≤ 2^201 ∧ 201 < s a := by
  have hl := h.lower
  have hm := h.size
  have ht := h.short.2 10 (by unfold scanWidth; omega)
  have hT := h.long.2 16 (by have := h.upper; omega)
  exact ⟨Nat.le_trans (initial_cost h) (Nat.pow_le_pow_right (by decide) (by omega)), by omega⟩

theorem long_room (h : Root p a t T) (hp : 510 ≤ p) :
    ∃ d, 5 ≤ d ∧ d < a ∧ 3*s d ≤ s a ∧ s d+23+1 ≤ p ∧ initialCost a t ≤ 2^(s d) := by
  obtain ⟨_,_,ht,hT,_⟩ := h.bounds
  have hl := h.lower
  have hu := h.upper
  have ha : 9 ≤ a := by
    by_cases h : a ≤ 8
    · have hv := Nat.pow_le_pow_right (by decide : 0 < 3) h
      unfold s at hl
      omega
    omega
  suffices u : ∃ d, 5 ≤ d ∧ d < a ∧ 3*s d ≤ s a ∧ s d+23+1 ≤ p ∧
      105+9*(2*a+1) ≤ s d by
    obtain ⟨d,h1,h2,h3,h4,h5⟩ := u
    exact ⟨d,h1,h2,h3,h4,Nat.le_trans (initial_cost h)
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  by_cases lo : a ≤ 10
  · exact ⟨5, by decide, by omega, by unfold s at *; omega, by unfold s; omega, by unfold s; omega⟩
  have ratio : s a = 729*s (a-6) := by
    unfold s
    conv => lhs; rw [show a = a-6+6 by omega,Nat.pow_add]
    omega
  refine ⟨a-6,by omega,by omega,by omega,by omega,?_⟩
  suffices e : ∀ j : Nat, 11 ≤ j → 105+9*(2*j+1) ≤ s (j-6) from e a (by omega)
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro h'
    by_cases e : j+1 = 11
    · rw [e]; decide
    specialize ih (by omega)
    unfold s at *
    rw [show j+1-6 = j-6+1 by omega, Nat.pow_succ]
    omega

#check Root.bounds
#check initial_cost
#check long_room
#print axioms root
#print axioms Root.bounds
#print axioms table_cost
#print axioms table_exp
#print axioms table_room
#print axioms initial_cost
#print axioms short_room
#print axioms long_room
end ReturnFocus.D300