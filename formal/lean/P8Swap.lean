import Locality

/-!
Two actual suffix lines per active cell. Tape indices include the old
clock prefix. The active predicate and the permutation do not depend on
the tap choices or the instruction.
-/
namespace ReturnFocus.P8Swap
open Locality

variable {p k r : Nat} {a : Cell p}

def idx (a : Cell p) : Nat := 2 * (a.val / 3) + (a.val % 3 - 1)

def start (a : Cell p) : Nat := 16 * (idx a - 64)

def Active (r : Nat) (a : Cell p) : Prop :=
  a.val % 3 ≠ 0 ∧ 64 ≤ idx a ∧ start a + 1 < r

def wire (k : Nat) (h : Active r a) (high : Bool) : Fin (k+r) :=
  ⟨k + (start a + high.toNat), by
    have := high.toNat_le
    have := h.2.2
    omega⟩

theorem wire_unique {b : Cell p} {u v : Bool} (ha : Active r a) (hb : Active r b)
    (e : wire k ha u = wire k hb v) : a = b ∧ u = v := by
  have hu := u.toNat_le
  have hv := v.toNat_le
  have h := congrArg Fin.val e
  change k + (start a + u.toNat) = k + (start b + v.toNat) at h
  unfold start at h
  obtain ⟨ha₀,ha₁,_⟩ := ha
  obtain ⟨hb₀,hb₁,_⟩ := hb
  have eq : idx a = idx b := by omega
  constructor
  · unfold idx at eq
    exact Fin.ext (by omega)
  · have e₁ : u.toNat = v.toNat := by omega
    cases u <;> cases v <;> first | rfl | contradiction

def Partner (j : Fin (k+r)) (z : Site p k r) : Prop :=
  ∃ (a : Cell p) (h : Active r a) (high : Bool), z = .cell a high ∧ j = wire k h high

noncomputable def S : Site p k r → Site p k r := by
  classical
  exact fun
    | .y u => .y u
    | .cell a high => if h : Active r a then .tape (wire k h high) else .cell a high
    | .tape j => if h : ∃ z : Site p k r, Partner j z then h.choose else .tape j

theorem S_y (h : Port) : S (.y h : Site p k r) = .y h := rfl

theorem S_inactive (h : ¬ Active r a) (high : Bool) :
    S (.cell a high : Site p k r) = .cell a high := by
  simp only [S, dite_eq_right h]

theorem S_active (h : Active r a) (high : Bool) :
    S (.cell a high : Site p k r) = .tape (wire k h high) := by
  simp only [S, dite_eq_left h]

theorem S_wire (h : Active r a) (high : Bool) :
    S (.tape (wire k h high) : Site p k r) = .cell a high := by
  have hx : ∃ z : Site p k r, Partner (wire k h high) z :=
    ⟨.cell a high, a, h, high, rfl, rfl⟩
  simp only [S, dite_eq_left hx]
  obtain ⟨b,hb,u,he,hj⟩ := hx.choose_spec
  obtain ⟨e,f⟩ := wire_unique h hb hj
  rw [he,e,f]

theorem S_free {j : Fin (k+r)} (h : ¬ ∃ z : Site p k r, Partner j z) :
    S (.tape j : Site p k r) = .tape j := by
  simp only [S, dite_eq_right h]

theorem S_tape (j : Fin (k+r)) :
    S (.tape j : Site p k r) = .tape j ∨
    ∃ a high, Active r a ∧ S (.tape j : Site p k r) = .cell a high := by
  by_cases h : ∃ z : Site p k r, Partner j z
  · obtain ⟨_,a,ha,high,_,rfl⟩ := h
    exact .inr ⟨a, high, ha, S_wire ha high⟩
  · exact .inl (S_free h)

theorem S_S (i : Site p k r) : S (S i) = i := by
  cases i with
  | y _ => rfl
  | cell a high =>
    by_cases h : Active r a
    · rw [S_active h, S_wire h]
    · rw [S_inactive h, S_inactive h]
  | tape j =>
    by_cases h : ∃ z : Site p k r, Partner j z
    · obtain ⟨_,a,ha,high,_,rfl⟩ := h
      rw [S_wire ha, S_active ha]
    · rw [S_free h, S_free h]

#check S_y
#check S_inactive
#check S_active
#check S_wire
#check S_free
#check S_tape
#check S_S
#print axioms wire_unique
#print axioms S_y
#print axioms S_inactive
#print axioms S_active
#print axioms S_wire
#print axioms S_free
#print axioms S_tape
#print axioms S_S
end ReturnFocus.P8Swap
