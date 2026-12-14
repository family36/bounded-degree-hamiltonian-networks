import Formula
import ClockCycle

/- A small selector need not be presented as a transition graph.
   A fixed timetable of one-bit reads, with arbitrary finite control,
   compiles to Formula.Branch. The timetable may revisit input bits;
   it must not itself depend on the value of the input. -/
namespace ReturnFocus.Decoder
open ReturnFocus.Formula
variable {n r q k : Nat} {X Y : Type}

/-- A representation, not an assumption that all binary patterns occur. -/
structure Codec (X : Type) (r : Nat) where
  enc : X → Bits r
  dec : Bits r → X
  left : ∀ x, dec (enc x) = x

def bitCodec : Codec Bool 1 where
  enc x := fun _ => x
  dec x := x 0
  left _ := rfl

def product (c : Codec X r) (d : Codec Y q) : Codec (X × Y) (r+q) where
  enc z := ClockCycle.pack (ClockCycle.num (c.enc z.1), d.enc z.2)
  dec u :=
    let z := ClockCycle.unpack (s:=r) (b:=q) u
    (c.dec (ClockCycle.binary z.1), d.dec z.2)
  left z := by
    simp only [ClockCycle.unpack_pack, ClockCycle.binary_num, c.left, d.left]

/-- Any injective naming by r-bit integers suffices for a finite control. -/
noncomputable def numbered (start : X) (f : X → Fin (2^r))
    (hf : Function.Injective f) : Codec X r := by
  classical
  refine ⟨fun x => ClockCycle.binary (f x),
    fun u => if h : ∃ x, f x = ClockCycle.num u then h.choose else start, ?_⟩
  intro x
  simp only [ClockCycle.num_binary]
  split
  next h => exact hf h.choose_spec
  next h => exact (h ⟨x,rfl⟩).elim

structure ReadBit (n : Nat) (X : Type) where
  pos : Fin n
  upd : X → Bool → X

def run (x : Bits n) : List (ReadBit n X) → X → X
  | [], z => z
  | h::t, z => run x t (h.upd z (x h.pos))

structure Scan (n : Nat) (X : Type) where
  init : X
  tape : List (ReadBit n X)
  out : X → Bool

def answer (A : Scan n X) (x : Bits n) := A.out (run x A.tape A.init)

theorem run_append (x : Bits n) (u v : List (ReadBit n X)) (z : X) :
    run x (u ++ v) z = run x v (run x u z) := by
  induction u generalizing z with
  | nil => rfl
  | cons a u ih => exact ih _

def left (h : ReadBit n X) : ReadBit n (X × Y) :=
  ⟨h.pos, fun z b => (h.upd z.1 b,z.2)⟩

def right (h : ReadBit n Y) : ReadBit n (X × Y) :=
  ⟨h.pos, fun z b => (z.1,h.upd z.2 b)⟩

theorem run_left (x : Bits n) (t : List (ReadBit n X)) (a : X) (b : Y) :
    run x (t.map left) (a,b) = (run x t a,b) := by
  induction t generalizing a with
  | nil => rfl
  | cons h t ih => exact ih _

theorem run_right (x : Bits n) (t : List (ReadBit n Y)) (a : X) (b : Y) :
    run x (t.map right) (a,b) = (a,run x t b) := by
  induction t generalizing b with
  | nil => rfl
  | cons h t ih => exact ih _

/-- AND / OR / XOR are special cases. This is sequential reuse of a
    read-only input; the cost is the sum, not the product, of scan lengths. -/
def combine (f : Bool → Bool → Bool) (A : Scan n X) (B : Scan n Y) :
    Scan n (X × Y) :=
  ⟨(A.init,B.init), A.tape.map left ++ B.tape.map right,
    fun z => f (A.out z.1) (B.out z.2)⟩

theorem combine_ok (f : Bool → Bool → Bool) (A : Scan n X) (B : Scan n Y)
    (x : Bits n) :
    answer (combine f A B) x = f (answer A x) (answer B x) := by
  simp only [answer,combine,run_append,run_left,run_right]

theorem combine_length (f : Bool → Bool → Bool) (A : Scan n X) (B : Scan n Y) :
    (combine f A B).tape.length = A.tape.length + B.tape.length := by
  simp only [combine,List.length_append,List.length_map]

def negate (A : Scan n X) : Scan n X := { A with out := fun z => !(A.out z) }

theorem negate_ok (A : Scan n X) (x : Bits n) :
    answer (negate A) x = !(answer A x) := rfl

/-- Nonuniform relabeling of terminals is free; injectivity is unnecessary. -/
def rename {m : Nat} (g : Fin n → Fin m) (A : Scan n X) : Scan m X :=
  ⟨A.init,A.tape.map (fun h => ⟨g h.pos,h.upd⟩),A.out⟩

theorem rename_ok {m : Nat} (g : Fin n → Fin m) (A : Scan n X) (x : Bits m) :
    answer (rename g A) x = answer A (x ∘ g) := by
  have aux (t : List (ReadBit n X)) (z : X) :
      run x (t.map (fun h => ⟨g h.pos,h.upd⟩)) z = run (x ∘ g) t z := by
    induction t generalizing z with
    | nil => rfl
    | cons h t ih => exact ih _
  exact congrArg A.out (aux A.tape A.init)

/- Put the program counter ahead of the encoded registers. Values 0,...,L
   are sampling and terminal-test positions; L+1 and L+2 are fixed sinks.
   Even an empty scan has a well-defined transition and two distinct sinks. -/

def repr (k : Nat) (c : Codec X r) (i : Nat) (z : X) : Bits (k+r) :=
  ClockCycle.pack (ClockCycle.address (Nat.two_pow_pos k) i,c.enc z)

def pc (k r : Nat) (u : Bits (k+r)) : Nat :=
  (ClockCycle.unpack (s:=k) (b:=r) u).1.val

def registers (k : Nat) (c : Codec X r) (u : Bits (k+r)) : X :=
  c.dec (ClockCycle.unpack (s:=k) (b:=r) u).2

theorem pc_repr (c : Codec X r) (z : X) {i : Nat} (hi : i < 2^k) :
    pc k r (repr k c i z) = i := by
  rw [repr,pc,ClockCycle.unpack_pack]
  exact Nat.mod_eq_of_lt hi

theorem registers_repr (k : Nat) (c : Codec X r) (i : Nat) (z : X) :
    registers k c (repr k c i z) = z := by
  simp only [registers,repr,ClockCycle.unpack_pack,c.left]

def sink (k : Nat) (c : Codec X r) (A : Scan n X) (b : Bool) :=
  repr k c (A.tape.length+1+b.toNat) A.init

def entry (k : Nat) (c : Codec X r) (A : Scan n X) := repr k c 0 A.init

def program (k : Nat) (c : Codec X r) (A : Scan n X) (u : Bits (k+r)) :
    Branch n (k+r) :=
  let i := pc k r u
  let z := registers k c u
  match A.tape[i]? with
  | some h => .ask h.pos (repr k c (i+1) (h.upd z false))
                          (repr k c (i+1) (h.upd z true))
  | none => if i = A.tape.length then .go (sink k c A (A.out z)) else .go u

theorem sample (c : Codec X r) (A : Scan n X) (x : Bits n) (z : X)
    {i : Nat} {h : ReadBit n X} (hi : i < 2^k) (he : A.tape[i]? = some h) :
    move (program k c A) x (repr k c i z) = repr k c (i+1) (h.upd z (x h.pos)) := by
  simp only [move,program,pc_repr c z hi,registers_repr,he]
  cases x h.pos <;> rfl

theorem run_suffix (c : Codec X r) (A : Scan n X) (x : Bits n)
    (fit : A.tape.length + 3 ≤ 2^k) (l t : List (ReadBit n X))
    (ht : A.tape = l ++ t) (z : X) :
    iter (move (program k c A) x) t.length (repr k c l.length z) =
      repr k c A.tape.length (run x t z) := by
  induction t generalizing l z with
  | nil => simp [ht,iter,run]
  | cons h t ih =>
    have hl : l.length < 2^k := by
      rw [ht,List.length_append,List.length_cons] at fit
      omega
    have hh : A.tape[l.length]? = some h := by
      rw [ht,List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    rw [List.length_cons,Nat.add_comm t.length 1,iter_add,iter,iter,sample c A x z hl hh]
    simpa only [List.length_append,List.length_singleton,run] using
      ih (l ++ [h]) (by simp [ht]) (h.upd z (x h.pos))

theorem finish (c : Codec X r) (A : Scan n X) (x : Bits n) (z : X)
    (fit : A.tape.length + 3 ≤ 2^k) :
    move (program k c A) x (repr k c A.tape.length z) = sink k c A (A.out z) := by
  have hi : A.tape.length < 2^k := by omega
  simp [move,program,pc_repr c z hi,registers_repr]

theorem sink_pc (c : Codec X r) (A : Scan n X) (b : Bool)
    (fit : A.tape.length + 3 ≤ 2^k) :
    pc k r (sink k c A b) = A.tape.length + 1 + b.toNat :=
  pc_repr c _ (by have := b.toNat_le; omega)

theorem sink_stable (c : Codec X r) (A : Scan n X) (x : Bits n) (b : Bool)
    (fit : A.tape.length + 3 ≤ 2^k) (u : Nat) :
    iter (move (program k c A) x) u (sink k c A b) = sink k c A b := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have h : A.tape[A.tape.length + 1 + b.toNat]? = none :=
      List.getElem?_eq_none (by omega)
    have hn : A.tape.length + 1 + b.toNat ≠ A.tape.length := by omega
    rw [iter,ih]
    simp only [move,program,sink_pc c A b fit,h,ite_eq_right hn]

theorem evaluate (c : Codec X r) (A : Scan n X) (x : Bits n)
    (fit : A.tape.length + 3 ≤ 2^k) :
    iter (move (program k c A) x) (2^k) (entry k c A) = sink k c A (answer A x) := by
  have h : iter (move (program k c A) x) A.tape.length (entry k c A) =
      repr k c A.tape.length (run x A.tape A.init) :=
    run_suffix c A x fit [] _ rfl A.init
  have ht : 2^k = A.tape.length + 1 + (2^k - (A.tape.length + 1)) := by omega
  rw [ht,iter_add,iter,h,finish c A x _ fit,sink_stable c A x _ fit]
  rfl

theorem accepts (c : Codec X r) (A : Scan n X) (x : Bits n)
    (fit : A.tape.length + 3 ≤ 2^k) :
    iter (move (program k c A) x) (2^k) (entry k c A) = sink k c A true ↔
      answer A x = true := by
  rw [evaluate c A x fit]
  constructor
  · intro h
    have e := congrArg (pc k r) h
    rw [sink_pc _ _ _ fit,sink_pc _ _ _ fit] at e
    cases hv : answer A x <;> simp_all
  · intro h; rw [h]

private theorem bool_ext (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Composition with Formula.initial_decoder, without assuming a decoder
    oracle, an initialized work tape, or a privileged suffix length. -/
theorem physical {a K : Nat} (c : Codec X r) (A : Scan (Hierarchy.s a) X)
    (fit : A.tape.length + 3 ≤ 2^k) (hb : k+r ≤ K*(2*a+1)) :
    ∃ W : List Op, W.length ≤ Hierarchy.budget (14+2*K*(K+1)) a ∧
      ∀ (t : Nat) (hn : Hierarchy.s a ≤ t+1) (x : ClockROM.Tape t) (z i j d : Bool),
        operate W (x,(z,i,j),d) =
          (x,(z ^^ answer A (ClockROM.front hn x),i,j),d) := by
  obtain ⟨W,hw,hx⟩ := initial_decoder (program k c A) (by omega : k ≤ K*(2*a+1))
    hb (entry k c A) (sink k c A true)
  refine ⟨W,hw,?_⟩
  intro t hn x z i j d
  obtain ⟨b,he,hb'⟩ := hx t hn x z i j d
  rw [he,bool_ext _ _ (hb'.trans (accepts c A _ fit))]

/- A read can itself be a fixed scan of other bits. This allows serial
   composition of transducers by recomputation, not storage of a long
   output string. The two dummy reads have input-independent transitions. -/
variable {m : Nat}

def internal (d : Fin m) (f : X → X) : ReadBit m X := ⟨d,fun z _ => f z⟩

def chunk (d : Fin m) (B : Fin n → Scan m Y) (y : Y) (h : ReadBit n X) :
    List (ReadBit m (X × Y)) :=
  let A := B h.pos
  [internal d (fun z => (z.1,A.init))] ++ A.tape.map right ++
    [internal d (fun z => (h.upd z.1 (A.out z.2),y))]

def substitute (d : Fin m) (A : Scan n X) (B : Fin n → Scan m Y) (y : Y) :
    Scan m (X × Y) :=
  ⟨(A.init,y),A.tape.flatMap (chunk d B y),fun z => A.out z.1⟩

theorem chunk_ok (d : Fin m) (B : Fin n → Scan m Y) (y : Y) (h : ReadBit n X)
    (x : Bits m) (a : X) :
    run x (chunk d B y h) (a,y) = (h.upd a (answer (B h.pos) x),y) := by
  simp only [chunk,run_append,run,internal,run_right,answer]

theorem substitute_ok (d : Fin m) (A : Scan n X) (B : Fin n → Scan m Y)
    (y : Y) (x : Bits m) :
    answer (substitute d A B y) x = answer A (fun i => answer (B i) x) := by
  have aux (t : List (ReadBit n X)) (a : X) :
      run x (t.flatMap (chunk d B y)) (a,y) =
        (run (fun i => answer (B i) x) t a,y) := by
    induction t generalizing a with
    | nil => rfl
    | cons h t ih =>
      rw [List.flatMap_cons,run_append,chunk_ok,ih,run]
  simp only [answer,substitute,aux]

theorem substitute_length (d : Fin m) (A : Scan n X) (B : Fin n → Scan m Y)
    (y : Y) (L : Nat) (hL : ∀ i, (B i).tape.length ≤ L) :
    (substitute d A B y).tape.length ≤ A.tape.length * (L+2) := by
  have aux (t : List (ReadBit n X)) :
      (t.flatMap (chunk d B y)).length ≤ t.length * (L+2) := by
    induction t with
    | nil => simp
    | cons h t ih =>
      have hh : (chunk d B y h).length ≤ L+2 := by
        simp only [chunk,List.length_append,List.length_singleton,List.length_map]
        have := hL h.pos
        omega
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih hh
  exact aux A.tape

/-- A mask can describe high padding, exact values of fixed fields, or
    a repeated test on a sparse subset of an address. -/
def mask (tests : List (Fin n × Bool)) : Scan n Bool :=
  ⟨true, tests.map (fun p => ⟨p.1,fun a b => a && (b == p.2)⟩),id⟩

theorem mask_ok (tests : List (Fin n × Bool)) (x : Bits n) :
    answer (mask tests) x = true ↔ ∀ p ∈ tests, x p.1 = p.2 := by
  have aux (t : List (Fin n × Bool)) (z : Bool) :
      run x (mask t).tape z = true ↔ z = true ∧ ∀ p ∈ t, x p.1 = p.2 := by
    induction t generalizing z with
    | nil => simp [mask,run]
    | cons h t ih =>
      change run x (mask t).tape (z && (x h.1 == h.2)) = true ↔ _
      rw [ih]
      simp [and_assoc]
  change run x (mask tests).tape true = true ↔ _
  simpa using aux tests true

/-- Polynomially many visits and constant-size register codes imply
    logarithmically many program-counter bits. -/
theorem polynomial_fit {a B d L : Nat} (hL : L ≤ B * (Hierarchy.s a)^d) :
    L+3 ≤ 2^((B+3+d)*(2*a+1)) := by
  have hp : 0 < (Hierarchy.s a)^d := Nat.pow_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have h := Nat.mul_le_mul (Nat.le_of_lt (Hierarchy.linear (B+3)))
    (Nat.pow_le_pow_left (Hierarchy.clock_bits a) d)
  rw [← Nat.pow_mul,← Nat.pow_add] at h
  have hu := Nat.mul_le_mul_left (B+3) (show 1 ≤ 2*a+1 by omega)
  rw [Nat.mul_one] at hu
  refine Nat.le_trans (by rw [Nat.add_mul]; omega : L+3 ≤ (B+3)*(Hierarchy.s a)^d)
    (Nat.le_trans h (Nat.pow_le_pow_right (by decide) ?_))
  rw [Nat.add_mul (B+3) d, Nat.mul_comm (2*a+1) d]
  omega

def coefficient (B d r : Nat) := 14+2*(B+3+d+r)*(B+3+d+r+1)

theorem polynomial_physical {a B d : Nat} (c : Codec X r) (A : Scan (Hierarchy.s a) X)
    (hL : A.tape.length ≤ B * (Hierarchy.s a)^d) :
    ∃ W : List Op, W.length ≤ Hierarchy.budget (coefficient B d r) a ∧
      ∀ (t : Nat) (hn : Hierarchy.s a ≤ t+1) (x : ClockROM.Tape t) (z i j e : Bool),
        operate W (x,(z,i,j),e) =
          (x,(z ^^ answer A (ClockROM.front hn x),i,j),e) := by
  have hr := Nat.mul_le_mul_left r (show 1 ≤ 2*a+1 by omega)
  rw [Nat.mul_one] at hr
  exact physical (K:=B+3+d+r) c A (polynomial_fit hL)
    (by rw [Nat.add_mul (B+3+d) r]; omega)

/- Concrete arithmetic on two little-endian fields. Pairs can repeat
   coordinates and need not occupy contiguous or disjoint intervals. -/

def value (x : Bits n) : List (Fin n) → Nat
  | [] => 0
  | i :: t => (x i).toNat + 2 * value x t

def transfer (sub u v carry : Bool) : Bool :=
  if sub then decide (u.toNat < v.toNat + carry.toNat)
  else decide (2 ≤ u.toNat + v.toNat + carry.toNat)

/-- The first register holds the first operand for just one microstep. -/
def digits (sub : Bool) : List (Fin n × Fin n) → List (ReadBit n (Bool × Bool))
  | [] => []
  | (i,j) :: t =>
      ⟨i,fun z b => (b,z.2)⟩ ::
      ⟨j,fun z b => (false,transfer sub z.1 b z.2)⟩ ::
      digits sub t

def ripple (sub carry : Bool) (pairs : List (Fin n × Fin n)) : Scan n (Bool × Bool) :=
  ⟨(false,carry),digits sub pairs,Prod.snd⟩

theorem ripple_length (sub carry : Bool) (pairs : List (Fin n × Fin n)) :
    (ripple sub carry pairs).tape.length = 2 * pairs.length := by
  change (digits sub pairs).length = _
  induction pairs with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨i,j⟩ := p
    simp only [digits,List.length_cons,ih]
    omega

theorem ripple_ok (sub carry : Bool) (pairs : List (Fin n × Fin n)) (x : Bits n) :
    answer (ripple sub carry pairs) x = true ↔
      if sub then value x (pairs.map Prod.fst) < value x (pairs.map Prod.snd) + carry.toNat
      else 2^pairs.length ≤ value x (pairs.map Prod.fst) +
        value x (pairs.map Prod.snd) + carry.toNat := by
  induction pairs generalizing carry with
  | nil => cases sub <;> cases carry <;> simp [answer,ripple,run,digits,value]
  | cons p t ih =>
    obtain ⟨i,j⟩ := p
    change answer (ripple sub (transfer sub (x i) (x j) carry) t) x = true ↔ _
    rw [ih]
    simp only [List.map_cons,List.length_cons,Nat.pow_succ,value]
    cases sub <;> cases carry <;> cases x i <;> cases x j <;>
      simp [transfer,Bool.toNat] <;> omega

/- Exact addresses in the chronological R,L,R,L commutator tree.
   An address is read in base 4, most significant pair first. Only the
   low bit of each pair chooses a child. Its complement is the next
   predicate-number bit. -/
abbrev Path := List (Bool × Bool)

def ordinal : Path → Nat
  | [] => 0
  | (u,v)::t => (2*u.toNat+v.toNat) * (2^t.length * 2^t.length) + ordinal t

def predicate : Path → Nat
  | [] => 0
  | (_,v)::t => (if v then 0 else 2^t.length) + predicate t

def label (f : Guard.Frame X) : Path → Guard.Frame X
  | [] => f
  | (_,v)::t => label (Guard.turn f (if v then Guard.leftTurn else Guard.rightTurn)) t

private theorem block_hit (pre body post : List X) {i j : Nat} {z : X}
    (h : body[i]? = some z) (hj : j = pre.length + i) :
    (pre ++ body ++ post)[j]? = some z := by
  have hi : i < body.length := by
    by_cases hnot : body.length ≤ i
    · rw [List.getElem?_eq_none hnot] at h
      contradiction
    omega
  rw [hj,List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,h]

private theorem quarters {m i : Nat} {a b : X} (l r : List X)
    (hl : l.length = m) (hr : r.length = m)
    (ha : l[i]? = some a) (hb : r[i]? = some b) (u v : Bool) :
    (r ++ l ++ r ++ l)[(2*u.toNat+v.toNat)*m+i]? = some (if v then a else b) := by
  cases u <;> cases v
  · simpa [List.append_assoc] using
      block_hit [] r (l ++ r ++ l) hb
        (j:=(2*false.toNat+false.toNat)*m+i) (by simp)
  · simpa [List.append_assoc] using
      block_hit r l (r ++ l) ha (j:=(2*false.toNat+true.toNat)*m+i) (by simp [hr])
  · simpa [List.append_assoc] using
      block_hit (r ++ l) r l hb (j:=(2*true.toNat+false.toNat)*m+i)
        (by simp [hl,hr]; omega)
  · simpa [List.append_assoc] using
      block_hit (r ++ l ++ r) l [] ha (j:=(2*true.toNat+true.toNat)*m+i)
        (by simp [hl,hr]; omega)

theorem tree_address (f : Guard.Frame X) (t : Path) (i : Nat) :
    (Guard.tree f t.length i)[ordinal t]? = some (i + predicate t,label f t) := by
  induction t generalizing f i with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨u,v⟩ := h
    have eq := quarters _ _ (Guard.tree_length (Guard.turn f Guard.leftTurn) t.length i)
      (Guard.tree_length (Guard.turn f Guard.rightTurn) t.length (i+2^t.length))
      (ih _ _) (ih _ _) u v
    rw [List.length_cons,Guard.tree,ordinal,eq]
    cases v <;> simp [predicate,label,Nat.add_assoc]

#print axioms tree_address
#print axioms combine_ok
#print axioms rename_ok
#print axioms accepts
#print axioms physical
#print axioms substitute_ok
#print axioms substitute_length
#print axioms mask_ok
#print axioms polynomial_physical
#print axioms ripple_ok
#print axioms ripple_length
end ReturnFocus.Decoder
