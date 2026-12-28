import D300Compare
import GuardScan

/-!
Raw fields, signed comparisons restricted to their intended domain,
and the six-point permutation of an actual GuardScan.path.
-/
namespace ReturnFocus.D300Formula
open ClockCycle
open Formula (Bits)
open BinaryScan (bit)
variable {n L h t : Nat} {u : Bits n → Nat}

/-- Every output bit is a literal or a constant, including high bits. -/
def Raw (u : Bits n → Nat) := ∀ j, Reads 0 (fun x => bit (u x) j = true)

theorem Raw.constant (a : Nat) : Raw (fun _ : Bits n => a) :=
  fun j => Reads.constant (bit a j = true)

theorem Raw.clock (n : Nat) : Raw (ClockCycle.value n) := by
  intro j
  by_cases hj : j < n
  · apply (Reads.lit ⟨j,hj⟩).congr
    intro x
    rw [BinaryScan.bit_clock x ⟨j,hj⟩]
  · apply (Reads.constant False).congr
    intro x
    have hx : ClockCycle.value n x < 2^j := Nat.lt_of_lt_of_le (value_lt n x)
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [BinaryScan.bit_high _ _ hx]

theorem Raw.div (hu : Raw u) (k : Nat) : Raw (fun x => u x / 2^k) := by
  intro j
  simp only [BinaryScan.bit_div]
  exact hu _

theorem Raw.mod (hu : Raw u) (k : Nat) : Raw (fun x => u x % 2^k) := by
  intro j
  by_cases hj : j < k
  · simp only [BinaryScan.bit_mod _ _ _ hj]
    exact hu _
  · apply (Reads.constant False).congr
    intro x
    have hx : u x % 2^k < 2^j := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [BinaryScan.bit_high _ _ hx]

theorem Raw.mul (hu : Raw u) (k : Nat) : Raw (fun x => u x * 2^k) := by
  intro j
  simp only [BinaryScan.bit_mul]
  by_cases hj : j < k
  · simp only [ite_eq_left hj]; exact Reads.constant _
  · simp only [ite_eq_right hj]; exact hu _

theorem Raw.predicate (hu : Raw u) (h : Nat) :
    Raw (fun x => Decoder.predicate (GuardScan.path h (u x))) := by
  intro j
  by_cases hj : j < h
  · apply (hu (2*j)).neg.congr
    intro x
    dsimp only
    rw [GuardScan.path,GuardScan.pred_bit _ _ _ _ hj]
    simp
  · apply (Reads.constant False).congr
    intro x
    have hx : Decoder.predicate (GuardScan.path h (u x)) < 2^j :=
      Nat.lt_of_lt_of_le (GuardScan.pred_fits h u x)
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [BinaryScan.bit_high _ _ hx]

theorem Reads.one {p : Bits n → Bool} (hp : Reads 0 (fun x => p x = true))
    (A : Bool → Prop) : Reads 0 (fun x => A (p x)) := by
  by_cases ht : A true <;> by_cases hf : A false
  · exact (Reads.constant True).congr (fun x => by cases p x <;> simp [ht,hf])
  · exact hp.congr (fun x => by cases p x <;> simp [ht,hf])
  · exact hp.neg.congr (fun x => by cases p x <;> simp [ht,hf])
  · exact (Reads.constant False).congr (fun x => by cases p x <;> simp [ht,hf])

/-- A single test of all designated clock bits, allowing some bits to
    be unrestricted. -/
theorem Reads.mask {T : Nat} (hn : n ≤ 2^T) (A : Fin n → Bool → Prop) :
    Reads T (fun x => ∀ j, A j (x j)) := by
  have hm : ∀ j, Reads 0 (fun x => A j (x j)) :=
    fun j => Reads.one (p:=fun x => x j) (Reads.lit j) (A j)
  exact (Reads.forallFin hn hm).raise (by omega)

/-- The sign test only has to agree on the candidate domain A. This
    retains the comparison depth even if high bits must be tested
    separately in a different conjunct. -/
theorem signed4_on (ht : L ≤ 2^t) (A : Bits n → Prop) (f : Fin 4 → Bits n → Nat)
    (hb : ∀ x, A x → ∀ i, f i x < 2^L) (hf : ∀ i, Raw (f i))
    (neg : Fin 4 → Bool) (C : Int) :
    ∃ e : Formula.Expr n, D e ≤ 6+4*t ∧ ∀ x, A x →
      (Formula.val x e = true ↔
        signed (neg 0) (f 0 x) + signed (neg 1) (f 1 x) +
        signed (neg 2) (f 2 x) + signed (neg 3) (f 3 x) + C < 0) := by
  obtain ⟨e,hd,hv⟩ := Reads.signed4 ht (fun i x => f i x % 2^L)
    (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
    (fun j _ i => (hf i).mod L j) neg C
  refine ⟨e,hd,fun x hx => ?_⟩
  simpa only [Nat.mod_eq_of_lt (hb x hx _)] using hv x

/-- Encode a machine state by a three-bit code. Only the left inverse
    property is used, so the two unused codes for six points are harmless. -/
theorem Reads.scan_one {σ : Type} (c : Decoder.Codec σ 3) (ht : h ≤ 2^t)
    (p : Nat → Bits n → Bool) (hp : ∀ j, j < h → Reads 0 (fun x => p j x = true))
    (step : Bool → σ → σ) (i v : σ) :
    Reads (4*t) (fun x => walk (fun j y => step (p j y)) x 0 h i = v) := by
  let enc (s : σ) := num (c.enc s)
  let dec (s : Fin (2^3)) := c.dec (binary s)
  have left (s : σ) : dec (enc s) = s := by simp [dec,enc,binary_num,c.left]
  let δ (j : Nat) (x : Bits n) (s : Fin (2^3)) := enc (step (p j x) (dec s))
  have lift (x : Bits n) (l : Nat) :
      walk δ x 0 l (enc i) = enc (walk (fun j y => step (p j y)) x 0 l i) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [walk,ih,walk]
      simp only [δ,left]
  have hd : ∀ j, j < h → ∀ a b, Reads 0 (fun x => δ j x a = b) := by
    intro j hj a b
    exact Reads.one (p:=p j) (hp j hj) (fun z => enc (step z (dec a)) = b)
  have hl := Reads.scan δ (by decide) hd (j:=0) ht (by omega) (enc i) (enc v)
  apply (hl.raise (show 0+4*t ≤ 4*t by omega)).congr
  intro x
  rw [lift]
  exact ⟨fun e => by simpa only [left] using congrArg dec e,congrArg enc⟩

/-- Since turns precompose the frame, the low address pair acts first
    on the point. The higher bit of each pair has no effect on the frame. -/
theorem route_action {α : Type} (f : Guard.Frame α) (u : Bits n → Nat)
    (x : Bits n) (h : Nat) (i : Guard.P) :
    (Decoder.label f (GuardScan.path h (u x))).pt i =
      f.pt (walk (fun j y => (GuardScan.direction (bit (u y) (2*j))).go) x 0 h i) := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih =>
    rw [GuardScan.path,GuardScan.pairs,Decoder.label,walk,Nat.zero_add]
    exact ih _

theorem Reads.route_point (hu : Raw u) (ht : h ≤ 2^t) (i v : Guard.P) :
    Reads (4*t) (fun x =>
      (Decoder.label GuardScan.identity (GuardScan.path h (u x))).pt i = v) := by
  apply (Reads.scan_one GuardScan.pointCodec ht (fun j x => bit (u x) (2*j))
    (fun _ _ => hu _) (fun b => (GuardScan.direction b).go) i v).congr
  intro x
  rw [route_action]
  rfl

/-- Equality of the entire permutation is the conjunction of the six
    image tests. The codec can repeat some tests in its spare slots. -/
theorem Reads.route (hu : Raw u) (ht : h ≤ 2^t) (q : GuardScan.Perm) :
    Reads (4*t+3) (fun x =>
      Decoder.label GuardScan.identity (GuardScan.path h (u x)) = q) := by
  let c := GuardScan.pointCodec
  have hp (k : Fin (2^3)) := Reads.route_point hu ht
    (c.dec (binary k)) (q.pt (c.dec (binary k)))
  apply (Reads.forallFin (b:=3) (Nat.le_refl _) hp).congr
  intro x
  constructor
  · intro he
    apply GuardScan.frame_ext
    intro i
    simpa only [binary_num,c.left] using he (num (c.enc i))
  · intro he k
    rw [he]

#check Raw.constant
#print axioms Raw.constant
#check Raw.clock
#print axioms Raw.clock
#check Raw.div
#print axioms Raw.div
#check Raw.mod
#print axioms Raw.mod
#check Raw.mul
#print axioms Raw.mul
#check Raw.predicate
#print axioms Raw.predicate
#check Reads.mask
#print axioms Reads.mask
#check signed4_on
#print axioms signed4_on
#check Reads.one
#print axioms Reads.one
#check Reads.scan_one
#print axioms Reads.scan_one
#check route_action
#print axioms route_action
#check Reads.route_point
#print axioms Reads.route_point
#check Reads.route
#print axioms Reads.route
end ReturnFocus.D300Formula
