import GuardScan

/-!
The point map of a frame is injective. Delete its first image and
renumber the remaining values. Repeating this gives a mixed-radix
name for each permutation, with 6! = 720 possible names at size six.
This name is only used to count the branches of LocalCover.
-/
namespace ReturnFocus.D300Cert
open GuardScan (Perm)
namespace Ranking

abbrev Injection (n : Nat) := {f : Fin n → Fin n // Function.Injective f}

def smaller {n : Nat} (u v : Fin (n+1)) (h : v ≠ u) : Fin n :=
  ⟨if v.val < u.val then v.val else v.val-1,by split <;> omega⟩

theorem smaller_inj {n : Nat} {u v a b : Fin (n+1)} (ha : a ≠ u) (hb : b ≠ v)
    (he : u = v) (h : smaller u a ha = smaller v b hb) : a = b := by
  subst v
  have hl := congrArg Fin.val h
  simp only [smaller] at hl
  split at hl <;> split at hl <;> omega

theorem away {n : Nat} (f : Injection (n+1)) (i : Fin n) : f.val i.succ ≠ f.val 0 :=
  fun h => Fin.succ_ne_zero i (f.property h)

def tail {n : Nat} (f : Injection (n+1)) : Injection n :=
  ⟨fun i => smaller (f.val 0) (f.val i.succ) (away f i),by
    intro i j h
    have hi := f.property (smaller_inj (away f i) (away f j) rfl h)
    exact Fin.succ_inj.mp hi⟩

theorem ext {n : Nat} {f g : Injection (n+1)} (e : f.val 0 = g.val 0)
    (h : tail f = tail g) : f = g := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact e
  | succ j =>
    exact smaller_inj (away f j) (away g j) e (congrArg (fun z => z.val j) h)

def count : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*count n

theorem block {m : Nat} {a b : Nat} (ha : a < b) (i : Fin m) :
    a*m+i.val < b*m := by
  have := Nat.mul_le_mul_right m ha
  rw [Nat.succ_mul] at this
  omega

def pair {n m : Nat} (a : Fin n) (b : Fin m) : Fin (n*m) :=
  ⟨a.val*m+b.val,block a.isLt b⟩

theorem pair_inj {n m : Nat} {a c : Fin n} {b d : Fin m} (h : pair a b = pair c d) :
    a = c ∧ b = d := by
  have he := congrArg Fin.val h
  simp only [pair] at he
  rcases Nat.lt_trichotomy a.val c.val with hl|heq|hg
  · have := block hl b
    omega
  · rw [heq] at he
    omega
  · have := block hg d
    omega

def rank : (n : Nat) → Injection n → Fin (count n)
  | 0, _ => ⟨0,Nat.zero_lt_one⟩
  | n+1, f => pair (f.val 0) (rank n (tail f))

theorem rank_inj (n : Nat) : Function.Injective (rank n) := by
  induction n with
  | zero =>
    intro f g _
    exact Subtype.ext (funext fun i => Fin.elim0 i)
  | succ n ih =>
    intro f g h
    rw [rank,rank] at h
    obtain ⟨h₀,h₁⟩ := pair_inj h
    exact ext h₀ (ih h₁)

def index : Guard.P → Fin 6
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5

def point (i : Fin 6) : Guard.P :=
  match i.val with
  | 0 => .a | 1 => .b | 2 => .c | 3 => .d | 4 => .e | _ => .f

theorem left (j : Guard.P) : point (index j) = j := by cases j <;> rfl

theorem right (j : Fin 6) : index (point j) = j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> rfl

def table (q : Perm) : Injection 6 :=
  ⟨fun i => index (q.pt (point i)),by
    intro i j h
    have he := congrArg (fun k => q.tag (point k)) h
    simp only [left,q.decode,Option.some.injEq] at he
    simpa only [right] using congrArg index he⟩

theorem table_inj : Function.Injective table := by
  intro q v h
  apply GuardScan.frame_ext
  intro i
  have he := congrArg (fun z => point (z.val (index i))) h
  simpa only [table,left] using he

def name (q : Perm) : Fin (2^10) :=
  ⟨(rank 6 (table q)).val,Nat.lt_of_lt_of_le (rank 6 (table q)).isLt (by decide)⟩

theorem name_inj : Function.Injective name := by
  intro q v h
  have he := congrArg Fin.val h
  exact table_inj (rank_inj 6 (Fin.ext he))

end Ranking

noncomputable def perm10 : Decoder.Codec Perm 10 :=
  Decoder.numbered GuardScan.identity Ranking.name Ranking.name_inj

#check perm10
#check Ranking.rank_inj
#print axioms Ranking.smaller_inj
#print axioms Ranking.away
#print axioms Ranking.ext
#print axioms Ranking.block
#print axioms Ranking.pair_inj
#print axioms Ranking.rank_inj
#print axioms Ranking.left
#print axioms Ranking.right
#print axioms Ranking.table_inj
#print axioms Ranking.name_inj
#print axioms perm10
end ReturnFocus.D300Cert

