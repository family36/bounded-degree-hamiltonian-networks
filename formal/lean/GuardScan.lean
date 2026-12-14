import BinaryScan

/-! The guard tree occupies 4^h addresses. Only the low bit of each
    base-four digit is needed for the label; the same bits, complemented,
    give the predicate offset. The label state is a permutation of the
    six named points, independent of the payload type. -/

namespace ReturnFocus.GuardScan
open ClockCycle
open Decoder
open ScanKit
open BinaryScan (bit Bits)

variable {α : Type} {h n R L m : Nat} {u : State n → Nat}

/- The path constructor also accepts arbitrary virtual pairs, ordered
   from the least significant digit upward in the source functions. -/

def pairs (a b : Nat → Bool) : Nat → Path
  | 0 => []
  | k+1 => (a k,b k) :: pairs a b k

theorem pairs_length (a b : Nat → Bool) (k : Nat) : (pairs a b k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pairs,List.length_cons,ih]

def path (h u : Nat) : Path :=
  pairs (fun j => bit u (2*j+1)) (fun j => bit u (2*j)) h

theorem path_length (h a : Nat) : (path h a).length = h := pairs_length _ _ _

private theorem digit (a j : Nat) :
    2*(bit a (j+1)).toNat + (bit a j).toNat = a / 2^j % 4 := by
  unfold bit
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  generalize a / 2^j = x
  have bv (w : Nat) : ((w % 2 == 1) : Bool).toNat = w % 2 := by
    have he : w % 2 = 0 ∨ w % 2 = 1 := by omega
    rcases he with h|h <;> rw [h] <;> rfl
  rw [bv,bv]
  omega

theorem ordinal_eq (h a : Nat) : ordinal (path h a) = a % 2^(2*h) := by
  induction h with
  | zero => simp [path,pairs,ordinal,Nat.mod_one]
  | succ h ih =>
    change ordinal ((bit a (2*h+1),bit a (2*h))::path h a) = _
    rw [ordinal,path_length,ih,digit,← Nat.pow_add,← Nat.two_mul,
      Nat.mul_succ,Nat.pow_add,Nat.mod_mul]
    rw [Nat.add_comm,Nat.mul_comm (a / 2^(2*h) % 4)]

theorem tree_at (f : Guard.Frame α) (h a i : Nat) :
    (Guard.tree f h i)[a % 2^(2*h)]? =
      some (i + predicate (path h a),label f (path h a)) := by
  have he := tree_address f (path h a) i
  rw [path_length,ordinal_eq] at he
  exact he

theorem tree_at_lt (f : Guard.Frame α) (h a i : Nat) (ha : a < 2^(2*h)) :
    (Guard.tree f h i)[a]? = some (i + predicate (path h a),label f (path h a)) := by
  simpa only [Nat.mod_eq_of_lt ha] using tree_at f h a i

theorem pred_lt (a b : Nat → Bool) (h : Nat) : predicate (pairs a b h) < 2^h := by
  induction h with
  | zero => exact Nat.zero_lt_one
  | succ h ih =>
    rw [pairs,predicate,pairs_length,Nat.pow_succ]
    split <;> omega

theorem pred_bit (a b : Nat → Bool) (h j : Nat) (hj : j < h) :
    bit (predicate (pairs a b h)) j = !(b j) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [pairs,predicate,pairs_length]
    have ht := pred_lt a b h
    by_cases hh : j < h
    · rw [← BinaryScan.bit_mod _ h j hh]
      have he : ((if b h then 0 else 2^h) + predicate (pairs a b h)) % 2^h =
          predicate (pairs a b h) := by
        cases b h <;> simp [Nat.mod_eq_of_lt ht]
      rw [he,ih hh]
    · have : j = h := by omega
      subst j
      cases e : b h with
      | true => simp [BinaryScan.bit_high _ _ ht]
      | false =>
        rw [ite_eq_right (by decide)]
        unfold bit
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos h),Nat.div_eq_of_lt ht]
        rfl

theorem predicate_bits (hu : Bits (2*h) R L u) :
    Bits h R L (fun x => predicate (path h (u x))) := by
  intro j hj
  have he : (fun x => bit (predicate (path h (u x))) j) =
      (fun x => !(bit (u x) (2*j))) :=
    funext (fun x => pred_bit _ _ _ _ hj)
  rw [he]
  exact (hu (2*j) (by omega)).not

/-! Finite control: a frame on the six abstract points is fully specified
    by the six images of its point map. A tag lookup uses no extra state. -/

abbrev Perm := Guard.Frame Guard.P
abbrev Six := Guard.P × Guard.P × Guard.P × Guard.P × Guard.P × Guard.P

def identity : Perm where
  pt := id
  tag := some
  decode _ := rfl
  encode _ _ h := (Option.some.inj h).symm

theorem frame_ext {f g : Guard.Frame α} (h : ∀ i, f.pt i = g.pt i) : f = g := by
  have ht : f.tag = g.tag := by
    funext x
    cases hf : f.tag x with
    | none =>
      cases hg : g.tag x with
      | none => rfl
      | some i =>
        have he := (h i).trans (g.encode x i hg)
        have hc := f.decode i
        rw [he,hf] at hc
        contradiction
    | some i =>
      have he : g.pt i = x := (h i).symm.trans (f.encode x i hf)
      rw [← he,g.decode]
  cases f
  cases g
  congr 1
  exact funext h

def applyPerm (f : Guard.Frame α) (q : Perm) : Guard.Frame α where
  pt i := f.pt (q.pt i)
  tag x := (f.tag x).bind q.tag
  decode i := by simp [f.decode,q.decode]
  encode x i h := by
    cases he : f.tag x with
    | none => simp [he] at h
    | some j =>
      simp [he] at h
      rw [q.encode j i h,f.encode x j he]

theorem apply_id (f : Guard.Frame α) : applyPerm f identity = f := frame_ext (fun _ => rfl)

theorem apply_turn (f : Guard.Frame α) (q : Perm) (d : Guard.Turn) :
    applyPerm f (Guard.turn q d) = Guard.turn (applyPerm f q) d :=
  frame_ext (fun _ => rfl)

def number : Guard.P → Fin (2^3)
  | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5

theorem number_inj : Function.Injective number := by
  intro i j h
  cases i <;> cases j <;> first | rfl | contradiction

def images (q : Perm) : Six := (q.pt .a,q.pt .b,q.pt .c,q.pt .d,q.pt .e,q.pt .f)

theorem images_inj : Function.Injective images := by
  intro q v e
  simp only [images, Prod.mk.injEq] at e
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := e
  apply frame_ext
  intro i
  cases i <;> assumption

noncomputable def pointCodec : Codec Guard.P 3 := numbered .a number number_inj
noncomputable def sixCodec : Codec Six 18 :=
  product pointCodec (product pointCodec
    (product pointCodec (product pointCodec (product pointCodec pointCodec))))

noncomputable def permCodec : Codec Perm 18 :=
  numbered identity (fun q => num (sixCodec.enc (images q))) (by
    intro x y h
    apply images_inj
    have he := congrArg (fun i => sixCodec.dec (binary i)) h
    simpa only [binary_num,sixCodec.left] using he)

def direction (v : Bool) : Guard.Turn := if v then Guard.leftTurn else Guard.rightTurn

def visits (m : Nat) : (h : Nat) → h ≤ m → List (ReadBit m Perm)
  | 0, _ => []
  | k+1, hk => ⟨⟨k,hk⟩,fun q v => Guard.turn q (direction v)⟩ ::
      visits m k (Nat.le_of_lt hk)

theorem visits_length (m h : Nat) (hm : h ≤ m) : (visits m h hm).length = h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [visits,List.length_cons,ih]

theorem visits_ok (f : Guard.Frame α) (x : State m) (a b : Nat → Bool) (h : Nat)
    (hm : h ≤ m) (he : ∀ j : Fin m, j.val < h → x j = b j.val) (q : Perm) :
    applyPerm f (Decoder.run x (visits m h hm) q) =
      label (applyPerm f q) (pairs a b h) := by
  induction h generalizing q with
  | zero => rfl
  | succ h ih =>
    rw [visits,Decoder.run,ih _ (fun j hj => he j (by omega)),apply_turn,
        he ⟨h,hm⟩ (Nat.lt_succ_self _),pairs,label]
    rfl

def scan (f : Guard.Frame α) (P : Guard.Frame α → Bool) (h : Nat) : Scan h Perm :=
  ⟨identity,visits h h (Nat.le_refl _),fun q => P (applyPerm f q)⟩

theorem scan_ok (f : Guard.Frame α) (P : Guard.Frame α → Bool)
    (a b : Nat → Bool) (h : Nat) :
    answer (scan f P h) (fun i => b i.val) = P (label f (pairs a b h)) := by
  simp only [answer,scan]
  rw [visits_ok f _ a b h _ (fun j _ => rfl),apply_id]

/-- Use a fixed schedule even when every bit is itself computed by
    a different scan. At zero input width no dummy read is needed. -/
theorem compose_fixed {X : Type} {T : Nat} (c : Codec X T) (A : Scan m X)
    {v : Fin m → State n → Bool} (hv : ∀ j, Test R L (v j))
    {f : State n → Bool} (hf : ∀ x, answer A (fun j => v j x) = f x) :
    Test (T+R) (A.tape.length*(L+2)) f := by
  by_cases hn : 0 < n
  · exact ScanKit.compose ⟨0,hn⟩ c A hv hf
  · have he : f = fun _ => f (fun _ => false) := by
      funext x
      apply congrArg f
      funext i
      have := i.isLt
      omega
    rw [he]
    exact ScanKit.constant _

theorem pairs_test (f : Guard.Frame α) (P : Guard.Frame α → Bool)
    (a b : Nat → State n → Bool) (hb : ∀ j < h, Test R L (b j)) :
    Test (18+R) (h*(L+2))
      (fun x => P (label f (pairs (fun j => a j x) (fun j => b j x) h))) := by
  have hh := compose_fixed permCodec (scan f P h)
    (v:=fun j => b j.val) (fun j => hb j.val j.isLt)
    (fun x => scan_ok f P (fun j => a j x) (fun j => b j x) h)
  simpa only [scan,visits_length] using hh

theorem label_test (f : Guard.Frame α) (P : Guard.Frame α → Bool) (hu : Bits (2*h) R L u) :
    Test (18+R) (h*(L+2)) (fun x => P (label f (path h (u x)))) :=
  pairs_test f P (fun j x => bit (u x) (2*j+1)) (fun j x => bit (u x) (2*j))
    (fun j hj => hu _ (by omega))

theorem pred_fits (h : Nat) (u : State n → Nat) :
    BinaryScan.Fits h (fun x => predicate (path h (u x))) :=
  fun _ => pred_lt _ _ _

theorem predicate_all (hu : Bits (2*h) R L u) (j : Nat) :
    Test R L (fun x => bit (predicate (path h (u x))) j) :=
  ((predicate_bits hu).extend (k:=j+1) (pred_fits _ _)) j (Nat.lt_succ_self _)

/-- The test can be stated against the actual word, not just against
    an abstract recursive label. A fixed start index does not change it. -/
theorem tree_test (f : Guard.Frame α) (P : Guard.Frame α → Bool)
    (hu : Bits (2*h) R L u) (i : Nat) :
    Test (18+R) (h*(L+2))
      (fun x => ((Guard.tree f h i)[u x % 2^(2*h)]?.map (fun e => P e.2)).getD false) := by
  simp only [tree_at,Option.map_some,Option.getD_some]
  exact label_test f P hu

theorem tree_bits (f : Guard.Frame α) (hu : Bits (2*h) R L u) :
    Bits h R L (fun x => ((Guard.tree f h 0)[u x % 2^(2*h)]?.map Prod.fst).getD 0) := by
  simp only [tree_at,Option.map_some,Option.getD_some,Nat.zero_add]
  exact predicate_bits hu

theorem tree_test_lt (f : Guard.Frame α) (P : Guard.Frame α → Bool)
    (hu : Bits (2*h) R L u) (hf : BinaryScan.Fits (2*h) u) (i : Nat) :
    Test (18+R) (h*(L+2))
      (fun x => ((Guard.tree f h i)[u x]?.map (fun e => P e.2)).getD false) := by
  have he (x : State n) : (u x) % 2^(2*h) = u x := Nat.mod_eq_of_lt (hf x)
  simpa only [he] using tree_test f P hu i

/-! Reading the actual selector address i + predicate for any fixed start i.
    Stream the h offset bits in the opposite order. Only one carry bit is
    needed, even if the requested result digit is far above the field. -/

def addCarry (a b c : Bool) := decide (2 ≤ a.toNat + b.toNat + c.toNat)
def addDigit (a b c : Bool) := a ^^ b ^^ c

private theorem digitParity (a b : Nat) (c : Bool) :
    addDigit (a%2 == 1) (b%2 == 1) c = ((a+b+c.toNat)%2 == 1) := by
  cases c <;> cases ha : (a%2 == 1) <;> cases hb : (b%2 == 1) <;>
    simp [addDigit] at ha hb ⊢ <;> omega

private theorem quotient (a b : Nat) (c : Bool) :
    (a+b+c.toNat)/2 = a/2 + b/2 + (addCarry (a%2 == 1) (b%2 == 1) c).toNat := by
  cases c <;> cases ha : (a%2 == 1) <;> cases hb : (b%2 == 1) <;>
    simp [addCarry] at ha hb ⊢ <;> omega

def carryReads (i : Nat) : (k : Nat) → k ≤ h → List (ReadBit h Bool)
  | 0, _ => []
  | k+1, hk =>
    carryReads i k (Nat.le_of_lt hk) ++ [⟨⟨k,hk⟩, fun c b => addCarry (bit i k) b c⟩]

theorem carry_length (i k : Nat) (hk : k ≤ h) : (carryReads i k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [carryReads,List.length_append,ih]; rfl

def fieldBits (a : Nat) : State h := fun j => bit a j.val

theorem carry_ok (i a k : Nat) (hk : k ≤ h) :
    (i+a)/2^k = i/2^k + a/2^k +
      (Decoder.run (fieldBits a) (carryReads i k hk) false).toNat := by
  induction k with
  | zero => simp [carryReads,Decoder.run]
  | succ k ih =>
    rw [carryReads,Decoder.run_append,Decoder.run,Decoder.run,Nat.pow_succ,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ih,quotient]
    rfl

def sumScan (h i j : Nat) : Scan h Bool :=
  if e : j < h then
    ⟨false,carryReads i j (Nat.le_of_lt e) ++
      [⟨⟨j,e⟩,fun c b => addDigit (bit i j) b c⟩],id⟩
  else
    ⟨false,carryReads i h (Nat.le_refl _),fun c => bit (i/2^h+c.toNat) (j-h)⟩

theorem sum_length (h i j : Nat) : (sumScan h i j).tape.length ≤ h := by
  unfold sumScan
  split <;> simp only [List.length_append,List.length_singleton,carry_length] <;> omega

theorem sum_ok (i a j : Nat) (ha : a < 2^h) :
    answer (sumScan h i j) (fieldBits a) = bit (i+a) j := by
  unfold sumScan
  split
  next hj =>
    simp only [answer,Decoder.run_append,Decoder.run,id_eq]
    conv => rhs; unfold bit; rw [carry_ok i a j (Nat.le_of_lt hj)]
    exact digitParity _ _ _
  next hj =>
    simp only [answer]
    have he := carry_ok i a h (Nat.le_refl _)
    rw [Nat.div_eq_of_lt ha,Nat.add_zero] at he
    rw [← he,BinaryScan.bit_div,Nat.add_sub_of_le (by omega)]

theorem offset_all (hu : Bits (2*h) R L u) (i j : Nat) :
    Test (1+R) (h*(L+2)) (fun x => bit (i + predicate (path h (u x))) j) := by
  have he := compose_fixed bitCodec (sumScan h i j)
    (v:=fun l x => bit (predicate (path h (u x))) l.val)
    (fun l => predicate_all hu _) (fun x => sum_ok i _ j (pred_fits h u x))
  exact he.monotone (Nat.le_refl _) (Nat.mul_le_mul_right _ (sum_length h i j))

theorem address_bits (f : Guard.Frame α) (hu : Bits (2*h) R L u) (i d : Nat) :
    Bits d (1+R) (h*(L+2))
      (fun x => ((Guard.tree f h i)[u x % 2^(2*h)]?.map Prod.fst).getD 0) := by
  simp only [tree_at,Option.map_some,Option.getD_some]
  exact fun j _ => offset_all hu i j

#print axioms ordinal_eq
#print axioms tree_at
#print axioms tree_at_lt
#print axioms pred_bit
#print axioms frame_ext
#print axioms pairs_test
#print axioms label_test
#print axioms predicate_bits
#print axioms predicate_all
#print axioms tree_test
#print axioms tree_test_lt
#print axioms tree_bits
#print axioms offset_all
#print axioms address_bits

end ReturnFocus.GuardScan
