import Bridge

/-!
Locality of the physical alphabet for the all-dimensions construction.
An input slot denotes one fixed wire per row, shared by every opcode.
The tables in the row grammar see *only* the displayed arguments.
The proof of locality requires no correctness, periodicity or bijectivity.
-/
namespace ReturnFocus.Locality
open ClockCycle
open ReturnFocus.Wiring
open ReturnFocus.Bridge

abbrev Port := Fin 64

inductive Pin where
  | y (k : Port)
  | lo | hi | head
  deriving DecidableEq

/-- Allocated once at each output, not once per letter. On a tape row,
    its two reflections occupy two of the five routing slots. -/
inductive Slot where
  | own | pin (u : Pin) | route (k : Fin 5)
  | triple (k : Fin 6) | pair (k : Fin 4) | mask (k : Fin 16)

def slots : List Slot :=
  [.own, .pin .lo, .pin .hi, .pin .head] ++
    (List.finRange 64).map (fun k => Slot.pin (.y k)) ++
    (List.finRange 5).map Slot.route ++ (List.finRange 6).map Slot.triple ++
    (List.finRange 4).map Slot.pair ++ (List.finRange 16).map Slot.mask

theorem num_slots : slots.length = 99 := by
  simp only [slots, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]

theorem all_slots (u : Slot) : u ∈ slots := by
  cases u with
  | pin v => cases v <;> simp [slots]
  | _ => simp [slots]

/-- Syntactic upper envelope. A missing control is represented by a
    dummy port argument that the truth table ignores. The exceptional
    ring letter is not wrapped in a further port guard. -/
inductive Row where
  | gate (a b : Pin) (f : Bool → Bool → Bool → Bool)
  | move (c : Port) (k : Fin 5) (f : Bool → Bool → Bool → Bool)
  | triple (c : Port) (f : Bool → Bool → State 6 → Bool)
  | bulk (c : Port) (f : Bool → Bool → State 16 → Bool)
  | ring (f : State 4 → State 16 → Bool)

def Row.read : Row → List Slot
  | .gate a b _ => [.own, .pin a, .pin b]
  | .move c k _ => [.own, .pin (.y c), .route k]
  | .triple c _ => .own :: .pin (.y c) :: (List.finRange 6).map Slot.triple
  | .bulk c _ => .own :: .pin (.y c) :: (List.finRange 16).map Slot.mask
  | .ring _ => (List.finRange 4).map Slot.pair ++ (List.finRange 16).map Slot.mask

def Row.run (x : Slot → Bool) : Row → Bool
  | .gate a b f => f (x .own) (x (.pin a)) (x (.pin b))
  | .move c k f => f (x .own) (x (.pin (.y c))) (x (.route k))
  | .triple c f => f (x .own) (x (.pin (.y c))) (x ∘ Slot.triple)
  | .bulk c f => f (x .own) (x (.pin (.y c))) (x ∘ Slot.mask)
  | .ring f => f (x ∘ Slot.pair) (x ∘ Slot.mask)

theorem Row.cost (r : Row) : r.read.length ≤ 20 := by
  cases r <;> simp only [Row.read, List.length_append, List.length_cons,
    List.length_map, List.length_finRange, List.length_nil] <;> decide

theorem Row.locality (r : Row) : Depends (fun x => r.run x) r.read := by
  intro x y h
  cases r with
  | gate a b f =>
    change f _ _ _ = f _ _ _
    rw [h .own (by simp [Row.read]), h (.pin a) (by simp [Row.read]),
        h (.pin b) (by simp [Row.read])]
  | move c k f =>
    change f _ _ _ = f _ _ _
    rw [h .own (by simp [Row.read]), h (.pin (.y c)) (by simp [Row.read]),
        h (.route k) (by simp [Row.read])]
  | triple c f =>
    have hv : x ∘ Slot.triple = y ∘ Slot.triple := funext fun j =>
      h (.triple j) (by simp [Row.read])
    change f _ _ _ = f _ _ _
    rw [h .own (by simp [Row.read]), h (.pin (.y c)) (by simp [Row.read]), hv]
  | bulk c f =>
    have hv : x ∘ Slot.mask = y ∘ Slot.mask := funext fun j =>
      h (.mask j) (by simp [Row.read])
    change f _ _ _ = f _ _ _
    rw [h .own (by simp [Row.read]), h (.pin (.y c)) (by simp [Row.read]), hv]
  | ring f =>
    have hv : x ∘ Slot.mask = y ∘ Slot.mask := funext fun j =>
      h (.mask j) (by simp [Row.read])
    have hp : x ∘ Slot.pair = y ∘ Slot.pair := funext fun j =>
      h (.pair j) (by simp [Row.read])
    change f _ _ = f _ _
    rw [hp, hv]

variable {Γ : Type} {s b p r c k : Nat}

/-- Fixed wiring and row tables. Even the large truth tables may not inspect
    additional state bits or receive the state as a hidden parameter. -/
structure Syntax (Γ : Type) (b : Nat) where
  wire : Fin b → Slot → Fin b
  code : Dye → Γ → Fin b → Row

def Syntax.act (L : Syntax Γ b) (β : Dye) (a : Γ) (x : State b) (i : Fin b) : Bool :=
  (L.code β a i).run (x ∘ L.wire i)

def Written (P : Word Γ s b) : Prop := ∃ L : Syntax Γ b, P.act = L.act

theorem single20 {P : Word Γ s b} (h : Written P) (β : Dye) (a : Γ) :
    Degree (P.act β a) 20 := by
  obtain ⟨L, eq⟩ := h
  rw [eq]
  intro i
  let f := L.code β a i
  refine ⟨f.read.map (L.wire i), by rw [List.length_map]; exact f.cost, ?_⟩
  intro x y he
  exact f.locality (x ∘ L.wire i) (y ∘ L.wire i)
    (fun j hj => he _ (List.mem_map.mpr ⟨j,hj,rfl⟩))

theorem rows {P : Word Γ s b} (h : Written P) : Rows P := by
  intro β a i
  obtain ⟨w,hw,hdep⟩ := single20 h β a i
  exact ⟨w,Nat.le_trans hw (by decide),hdep⟩

/-- All letters, including any number of ROM invocations, share the
    same 99 slots. No count or enumeration of labels is required. -/
theorem degree99 {P : Word Γ s b} (h : Written P) (β : Dye) :
    Degree (net (interp P β)) (s + 99) := by
  obtain ⟨L, eq⟩ := h
  let clock := (List.finRange s).map (Fin.castAdd b)
  have len : clock.length = s := by simp [clock]
  have clockEq (x y : State (s+b)) (h : ∀ i ∈ clock, x i = y i) :
      (unpack (s:=s) (b:=b) x).1 = (unpack (s:=s) (b:=b) y).1 := by
    apply congrArg num
    funext i
    exact h _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
  intro j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨clock, by omega, ?_⟩
    intro x y hxy
    simp only [net, pack, step, Fin.addCases_left, clockEq x y hxy]
  | right j =>
    let use := fun t => (L.wire j t).natAdd s
    refine ⟨clock ++ slots.map use, ?_, ?_⟩
    · rw [List.length_append, len, List.length_map, num_slots]
      exact Nat.le_refl _
    · intro x y hxy
      have hc := clockEq x y (fun i hi => hxy _ (List.mem_append.mpr (.inl hi)))
      have hs : (unpack (s:=s) (b:=b) x).2 ∘ L.wire j =
          (unpack (s:=s) (b:=b) y).2 ∘ L.wire j :=
        funext fun t => hxy (use t) (List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨t, all_slots t, rfl⟩)))
      simp only [net, pack, step, Fin.addCases_right, interp, eq, Syntax.act, hc, hs]

def language (Γ : Type) : Family Γ := fun _ _ _ {_} P => Written P

theorem rowLaw (Γ : Type) : RowLaw (language Γ) :=
  fun _ _ _ _ _ hp => rows hp

/-- The actual compiler can restrict the grammar (e.g. one exceptional
    instruction at zero and a succinct initial selector). -/
def Follows (V : Family Γ) : Prop :=
  ∀ p r a b (P : Word Γ (Hierarchy.s a) b), V p r a P → Written P

theorem inherited {V : Family Γ} (h : Follows V) : RowLaw V :=
  fun p r a b P hp => rows (h p r a b P hp)

theorem glue99 {A : Alphabet Γ c} {P : Word Γ s b} (hc : Compiled A p P)
    (h : Written P) :
    ∃ β : Dye, (∀ i, 3^p ≤ i → β i = false) ∧
      Full (net (interp P β)) (2^(s+b)) ∧
      Degree (net (interp P β)) (s + 99) := by
  obtain ⟨T,hT⟩ := Bridge.extension hc
  obtain ⟨β,hf,hβ⟩ := common_color p c T
  have ht := hT β (fun x u _ => hβ x u)
  exact ⟨β,hf,net_full _ ht.good,degree99 h β⟩

/-! ### Physical positions

In the packed state there are k already internalized clock bits, then
the low/high pairs, then 64 ports, then r permanent V bits. The logical
tape consists of the first and last of those intervals, in that order.
The next (outer) clock is not in these b bits: net prepends it. -/

abbrev Cell (p : Nat) := Fin (3^p)
abbrev dim (p k r : Nat) := k + (2 * 3^p + 64 + r)

inductive Site (p k r : Nat) where
  | y (h : Port)
  | cell (i : Cell p) (high : Bool)
  | tape (j : Fin (k+r))
  deriving DecidableEq

def encode : Site p k r → Fin (dim p k r)
  | .y h => ⟨k + 2 * 3^p + h.val, by unfold dim; omega⟩
  | .cell i hi => ⟨k + 2 * i.val + hi.toNat, by
      have := hi.toNat_le
      have hi' : i.val < 3^p := i.isLt
      unfold dim
      omega⟩
  | .tape j =>
    if hj : j.val < k then ⟨j.val, by unfold dim; omega⟩
    else ⟨j.val + (2 * 3^p + 64), by unfold dim; omega⟩

def decode (p k r : Nat) (j : Fin (dim p k r)) : Site p k r :=
  if h : j.val < k then .tape ⟨j.val, by omega⟩
  else if h : j.val < k + 2 * 3^p then
    .cell ⟨(j.val-k)/2, by omega⟩ (decide ((j.val-k)%2 = 1))
  else if h : j.val < k + 2 * 3^p + 64 then
    .y ⟨j.val - (k + 2 * 3^p), by omega⟩
  else .tape ⟨j.val - (2 * 3^p + 64), by
    have hj := j.isLt
    unfold dim at hj
    omega⟩

theorem decode_encode (i : Site p k r) : decode p k r (encode i) = i := by
  cases i with
  | y h =>
    simp only [encode]
    dsimp only [decode]
    (repeat' split) <;> try omega
    congr 1
    apply Fin.ext
    simp only
    omega
  | cell i hi =>
    have hi' : i.val < 3^p := i.isLt
    have := hi.toNat_le
    simp only [encode]
    dsimp only [decode]
    (repeat' split) <;> try omega
    congr 1
    · apply Fin.ext; simp only; omega
    · cases hi <;> simp <;> omega
  | tape j =>
    simp only [encode]
    split <;> simp only [decode] <;> (repeat' split) <;>
      first | omega | rfl | congr 1; apply Fin.ext; simp only; omega

theorem encode_decode (j : Fin (dim p k r)) : encode (decode p k r j) = j := by
  apply Fin.ext
  unfold decode
  (repeat' split) <;> simp only [encode] <;> (repeat' split) <;> try omega
  all_goals
    by_cases hx : (j.val-k)%2 = 1 <;> simp [hx] <;> omega

def residue (p i : Nat) : Cell p := ⟨i % 3^p, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def terminal (p k r : Nat) : Pin → Option (Site p k r)
  | .y h => some (.y h)
  | .lo => some (.cell (residue p 0) false)
  | .hi => some (.cell (residue p 0) true)
  | .head => if h : 0 < k + r then some (.tape ⟨0,h⟩) else none

/-- Pullbacks of the two reflections. The same operation is used on
    cell indices, tape positions, and ternary digit positions. -/
def mirror {n : Nat} (i : Fin n) (side : Bool) : Fin n :=
  ⟨(n + side.toNat - i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def digitMirror (i : Cell p) (side : Bool) : Cell p :=
  residue p (((List.finRange p).map fun j =>
    (i.val / 3^(mirror j side).val % 3) * 3^j.val).sum)

def digitSwap (i : Cell p) : Cell p :=
  residue p (3 * (i.val / 3) + (if i.val % 3 = 0 then 1 else
    if i.val % 3 = 1 then 0 else 2))

def route : Site p k r → Fin 5 → Site p k r
  | .cell i hi, j =>
    .cell (if j.val < 2 then mirror i (j.val == 1) else
      if j.val < 4 then digitMirror i (j.val == 3) else digitSwap i) hi
  | .tape i, j => .tape (mirror i (j.val == 1))
  | .y h, _ => .y h

/-! ### Fixed mask assignment -/

abbrev Taps (p k : Nat) := Cell p → Option (Fin k)

inductive Edge (k r : Nat) where
  | one | reserved (h : Port) | clock (i : Fin k)
  | extra (vs : Fin 16 → Option (Fin r))

def suffixSlot (r u : Nat) (j : Fin 16) : Option (Fin r) :=
  let v := 16 * (u - 64) + j.val
  if hv : v < r then some ⟨v,hv⟩ else none

def edge (t : Taps p k) (r : Nat) (i : Cell p) : Edge k r :=
  if i.val % 3 = 0 then
    match t i with
    | none => .one
    | some j => .clock j
  else
    let u := 2*(i.val / 3) + (i.val % 3 - 1)
    if h : u < 64 then .reserved ⟨u,h⟩
    else .extra (suffixSlot r u)

/-- Unused inputs use a dummy slot. Their value is never tested. -/
def Edge.source (p : Nat) : Edge k r → Fin 16 → Site p k r
  | .one, _ => .y 0
  | .reserved h, _ => .y h
  | .clock i, _ => .tape (i.castAdd r)
  | .extra vs, j =>
    match vs j with
    | some v => .tape (v.natAdd k)
    | none => .y 0

def Edge.weight (v : State 16) : Edge k r → Bool
  | .one => true
  | .reserved _ => v 0
  | .clock _ => !(v 0)
  | .extra vs => (List.finRange 16).all (fun j => (vs j).isNone || v j)

def Edge.bulk (v : State 16) : Edge k r → Bool
  | .reserved _ => false
  | e => e.weight v

def source (t : Taps p k) (i : Site p k r) : Slot → Site p k r
  | .own => i
  | .pin u => (terminal p k r u).getD i
  | .route j => route i j
  | .triple j =>
    match i with
    | .cell a _ => .cell (residue p (3*(a.val/3) + j.val/2)) (j.val%2 == 1)
    | _ => i
  | .pair j =>
    match i with
    | .cell a _ => .cell (residue p (a.val + j.val/2)) (j.val%2 == 1)
    | _ => i
  | .mask j =>
    match i with
    | .cell a _ => (edge t r a).source p j
    | _ => i

/-! ### Existence of a single tap table

A choice of an old clock bit in the packed prefix for every active
(a,l) may be arbitrary. Neither the number of layers nor an upper bound
on it occurs in the row theorem. -/

abbrev ClockSlots (k : Nat) := (a : Nat) → Fin (Wiring.width a) → Option (Fin k)

def Assigned (J : ClockSlots k) (i : Cell p) (j : Fin k) : Prop :=
  ∃ (a : Nat) (l : Fin (Wiring.width a)), 0 < a ∧
    Wiring.Tap i.val a l.val ∧ J a l = some j

theorem same_bit {J : ClockSlots k} {i : Cell p} {j u : Fin k}
    (hj : Assigned J i j) (hu : Assigned J i u) : j = u := by
  obtain ⟨a,l,_,hx,he⟩ := hj
  obtain ⟨b,m,_,hy,hf⟩ := hu
  obtain ⟨hab,hl⟩ := Wiring.unique_tap l.isLt m.isLt hx hy
  subst b
  have hm : l = m := Fin.ext hl
  subst m
  exact Option.some.inj (he.symm.trans hf)

theorem clock_table (p : Nat) (J : ClockSlots k) :
    ∃ t : Taps p k, ∀ i j, t i = some j ↔ Assigned J i j := by
  classical
  refine ⟨fun i => if h : ∃ j, Assigned J i j then some h.choose else none, ?_⟩
  intro i j
  dsimp only
  split
  next h =>
    constructor
    · intro hj
      rw [← Option.some.inj hj]
      exact h.choose_spec
    · intro hj
      exact congrArg some (same_bit h.choose_spec hj)
  next h =>
    exact ⟨by simp,fun hj => (h ⟨j,hj⟩).elim⟩

theorem clock_edge (r : Nat) {J : ClockSlots k} {t : Taps p k}
    (ht : ∀ i j, t i = some j ↔ Assigned J i j)
    {i : Cell p} {j : Fin k} (h : Assigned J i j) :
    edge t r i = .clock j := by
  have he := (ht i j).mpr h
  obtain ⟨_,_,ha,tap,_⟩ := h
  have hm := Nat.mod_eq_zero_of_dvd (Wiring.not_reserved ha tap)
  simp [edge, hm, he]

def eligible (u : Nat) := 3 * (u / 2) + 1 + u % 2

theorem reserved_edge (r : Nat) (t : Taps p k) (hm : 96 ≤ 3^p) (h : Port) :
    ∃ i : Cell p, i.val = eligible h.val ∧ edge t r i = .reserved h := by
  let i : Cell p := ⟨eligible h.val,by unfold eligible; omega⟩
  have hi : i.val = 3*(h.val / 2) + 1 + h.val % 2 := rfl
  have hn : i.val % 3 ≠ 0 := by omega
  have hu : 2*(i.val / 3) + (i.val % 3 - 1) = h.val := by omega
  refine ⟨i,rfl,?_⟩
  simp [edge, hn, hu, h.isLt]

theorem suffix_edge (t : Taps p k) (cap : r ≤ 16*(2*3^p/3-64)) (v : Fin r) :
    ∃ (i : Cell p) (j : Fin 16) (vs : Fin 16 → Option (Fin r)),
      i.val = eligible (64 + v.val / 16) ∧ j.val = v.val % 16 ∧
      edge t r i = .extra vs ∧ vs j = some v := by
  let u := 64 + v.val / 16
  let i : Cell p := ⟨eligible u, by unfold eligible u; omega⟩
  let j : Fin 16 := ⟨v.val % 16, Nat.mod_lt _ (by decide)⟩
  have hi : i.val = 3*(u / 2) + 1 + u % 2 := rfl
  have hn : i.val % 3 ≠ 0 := by omega
  have hu : 2*(i.val / 3) + (i.val % 3 - 1) = u := by omega
  have hs : ¬u < 64 := by unfold u; omega
  refine ⟨i,j,suffixSlot r u,rfl,rfl,?_,?_⟩
  · simp [edge, hn, hu, hs]
  · have hj : j.val = v.val % 16 := rfl
    have hv : 16*(u-64) + j.val = v.val := by unfold u; omega
    simp [suffixSlot, hv, v.isLt]

/-! ### The actual row tables for the physical letters -/

inductive Heavy where
  | ringMirror (side : Bool)
  | tapeMirror (side : Bool)
  | digitMirror (side : Bool)
  | digitSwap
  | rom
  | bulk
  | exchange (second : Bool) (u v : State 6)

inductive Op where
  | nop
  | flip (u : Pin)
  | cnot (a u : Pin)
  | toffoli (a b u : Pin)
  | swap (a b : Pin)
  | portEdge (h : Port)
  | heavy (guard : Option Port) (g : Heavy)
  | ring

def idle := Row.gate .lo .lo (fun x _ _ => x)

/-- If a required tape terminal is absent the instruction is a no-op. -/
def gate (i : Site p k r) (u a b : Pin) (f : Bool → Bool → Bool → Bool) : Row :=
  if terminal p k r u = some i ∧
      (terminal p k r a).isSome ∧ (terminal p k r b).isSome then
    .gate a b f
  else idle

def guarded (g : Option Port) (x c z : Bool) : Bool :=
  if g.isNone || c then z else x

def move (g : Option Port) (j : Fin 5) : Row :=
  .move (g.getD 0) j (guarded g)

/-- Read the low/high bit of one pair after a masked trit addition.
    A zero physical symbol is dead; Nat subtraction ensures that a dead
    right neighbour contributes zero. -/
def tritBit (hi : Bool) (x : State 4) (w : Bool) : Bool :=
  let a := (x 0).toNat + 2 * (x 1).toNat
  let b := (x 2).toNat + 2 * (x 3).toNat
  let z := if a == 0 || !w then a else 1 + ((a - 1) + (b - 1)) % 3
  if hi then z >= 2 else z % 2 == 1

def exchangeBit (u v : State 6) (j : Fin 6) (x : State 6) : Bool :=
  if (List.finRange 6).all (fun i => x i == u i) then v j
  else if (List.finRange 6).all (fun i => x i == v i) then u j
  else x j

def offset (i : Cell p) (hi : Bool) : Fin 6 :=
  ⟨2 * (i.val % 3) + hi.toNat, by have := hi.toNat_le; omega⟩

open Classical in
/-- Static colors depend only on the triple's start, not its contents. -/
noncomputable def heavyRow (t : Taps p k) (β : Dye) (g : Option Port) :
    Site p k r → Heavy → Row
  | .tape _, .tapeMirror side => move g (if side then 1 else 0)
  | .cell _ _, .ringMirror side => move g (if side then 1 else 0)
  | .cell _ _, .digitMirror side => move g (if side then 3 else 2)
  | .cell _ _, .digitSwap => move g 4
  | .cell i false, .rom =>
    .gate (.y (g.getD 0)) .lo (fun x c _ => guarded g x c (x ^^ β i.val))
  | .cell i false, .bulk =>
    .bulk (g.getD 0) (fun x c v => guarded g x c (x ^^ (edge t r i).bulk v))
  | .cell i hi, .exchange second u v =>
    if Wiring.Color (3 * (i.val / 3)) (if second then 2 else 1) then
      .triple (g.getD 0) (fun x c z =>
        guarded g x c (exchangeBit u v (offset i hi) z))
    else idle
  | _, _ => idle

def reserved (h : Port) : Nat := eligible h.val

noncomputable def physicalRow (t : Taps p k) (β : Dye) (i : Site p k r) :
    Op → Row
  | .nop => idle
  | .flip u => gate i u u u (fun x _ _ => !x)
  | .cnot a u => gate i u a a (fun x c _ => x ^^ c)
  | .toffoli a b u => gate i u a b (fun x c d => x ^^ (c && d))
  | .swap a b =>
    if terminal p k r a = some i then gate i a b b (fun _ x _ => x)
    else gate i b a a (fun _ x _ => x)
  | .portEdge h =>
    match i with
    | .cell a false =>
      if a.val = reserved h then .gate (.y h) (.y h) (fun x c _ => x ^^ c)
      else idle
    | _ => idle
  | .heavy g op => heavyRow t β g i op
  | .ring =>
    match i with
    | .cell a hi => .ring (fun x v => tritBit hi x ((edge t r a).weight v))
    | _ => idle

/-- Names can be any coding of the fixed alphabet. The same tap assignment
    and the same source map serve all letters at this physical stage. -/
noncomputable def machine (sz : b = dim p k r) (t : Taps p k)
    (opcode : Γ → Op) : Syntax Γ b where
  wire i slot :=
    (encode (source t (decode p k r (i.cast sz)) slot)).cast sz.symm
  code β a i := physicalRow t β (decode p k r (i.cast sz)) (opcode a)

noncomputable def program (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^s) → Γ) : Word Γ s b :=
  ⟨name,(machine sz t opcode).act⟩

theorem program_written (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^s) → Γ) :
    Written (program sz t opcode name) := ⟨machine sz t opcode,rfl⟩

/-- No per-row support estimate is a field of this family. -/
def physical (Γ : Type) : Family Γ := fun p r _ {b} P =>
  ∃ (k : Nat) (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op),
    P.act = (machine sz t opcode).act

theorem physical_follows (Γ : Type) : Follows (physical Γ) := by
  intro p r a b P h
  obtain ⟨k,sz,t,op,h⟩ := h
  exact ⟨machine sz t op,h⟩

theorem physical_rowLaw (Γ : Type) : RowLaw (physical Γ) :=
  inherited (physical_follows Γ)

theorem program_rows (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^s) → Γ) :
    Rows (program sz t opcode name) := rows (program_written sz t opcode name)

theorem program_degree (sz : b = dim p k r) (t : Taps p k) (opcode : Γ → Op)
    (name : Fin (2^s) → Γ) (β : Dye) :
    Degree (net (interp (program sz t opcode name) β)) (s + 99) :=
  degree99 (program_written sz t opcode name) β

/-! ### Restriction to compiler invariants

The bare physical family is intentionally large. StepLaw is *not*
asserted for every arbitrary address table or arbitrary ordering of
letters. V can enforce all extra invariants appropriate to the compiler.
-/

def stages (V : Family Γ) : Family Γ := fun p r a {_} P =>
  physical Γ p r a P ∧ V p r a P

theorem stages_rowLaw (V : Family Γ) : RowLaw (stages V) :=
  fun p r a b P h => physical_rowLaw Γ p r a b P h.1

/-- No support hypothesis remains. The two simulation obligations
    for words in this explicit grammar are not discharged here. -/
theorem physical_reduction (A : Alphabet Γ c) (V : Family Γ)
    (C D : Nat) (hC : 1 ≤ C)
    (hb : BaseLaw C D c (stages V)) (hs : StepLaw A D (stages V)) :
    ∃ d : Nat, ∀ n : Nat, Outcome n d :=
  Bridge.reduction A (stages V) C D hC hb hs (stages_rowLaw V)

#print axioms decode_encode
#print axioms encode_decode
#print axioms clock_table
#print axioms clock_edge
#print axioms reserved_edge
#print axioms suffix_edge
#print axioms Row.locality
#print axioms single20
#print axioms rowLaw
#print axioms inherited
#print axioms physical_rowLaw
#print axioms program_rows
#print axioms program_degree
#print axioms degree99
#print axioms glue99
#print axioms stages_rowLaw
#check physical_reduction
#print axioms physical_reduction
end ReturnFocus.Locality
