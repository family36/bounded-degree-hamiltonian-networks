import Rom
import PhysicalRing

/-!
The same arbitrary global dye β is used for both the query and the old
whole-ROM opcode. No equation identifying β with a freshly installed
local table is needed. In ClockROM, p denotes p+1 ternary digits.
-/

namespace ReturnFocus.RomIndex
open ClockROM
open ClockCycle
open ReturnFocus.Bridge

variable {Γ A : Type} {n p s c b t k r : Nat}

def digit : Digit → Nat
  | .zero => 0
  | .one => 1
  | .two => 2

def decode : Nat → Digit
  | 0 => .zero
  | 1 => .one
  | _ => .two

theorem dec_digit (d : Digit) : decode (digit d) = d := by cases d <;> rfl
theorem digit_lt (d : Digit) : digit d < 3 := by cases d <;> decide

theorem digit_dec (i : Nat) (hi : i < 3) : digit (decode i) = i := by
  rcases i with _|_|_|i
  · rfl
  · rfl
  · rfl
  · omega

/-- Low trit first. -/
def number : (n : Nat) → (Fin n → Digit) → Nat
  | 0, _ => 0
  | n+1, u => digit (u 0) + 3 * number n (fun j => u j.succ)

def trits (n i : Nat) : Fin n → Digit := fun j => decode ((i / 3^j.val)%3)

theorem number_lt (u : Fin n → Digit) : number n u < 3^n := by
  induction n with
  | zero => rw [number]; decide
  | succ n ih =>
    have h₁ := digit_lt (u 0)
    have h₂ := ih (fun j => u j.succ)
    rw [number,Nat.pow_succ]
    omega

theorem tridiv (x y : Nat) (hx : x < 3) (j : Nat) :
    (x + 3*y)/3^(j+1) = y/3^j := by
  rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hx,Nat.zero_add]

theorem trits_number (u : Fin n → Digit) : trits n (number n u) = u := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [trits,number,Fin.val_zero,Nat.pow_zero,Nat.div_one,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_lt _),dec_digit]
    | succ i =>
      simp only [trits,Fin.val_succ,number,tridiv _ _ (digit_lt _)]
      exact congrFun (ih (fun j => u j.succ)) i

theorem number_trits (i : Nat) (hi : i < 3^n) : number n (trits n i) = i := by
  induction n generalizing i with
  | zero => rw [number]; omega
  | succ n ih =>
    have he : (fun j : Fin n => trits (n+1) i j.succ) = trits n (i/3) := by
      funext j
      simp only [trits,Fin.val_succ,Nat.pow_succ',Nat.div_div_eq_div_mul]
    have hl : i/3 < 3^n := by rw [Nat.pow_succ] at hi; omega
    rw [number,he,ih _ hl]
    simp only [trits,Fin.val_zero,Nat.pow_zero,Nat.div_one,
      digit_dec _ (Nat.mod_lt _ (by decide : 0 < 3)),Nat.mod_add_div]

def cell (u : Site p) : Fin (3^(p+1)) := ⟨number _ u,number_lt u⟩
def pos (i : Fin (3^(p+1))) : Site p := trits _ i.val

theorem pos_cell (u : Site p) : pos (cell u) = u := trits_number u
theorem cell_pos (i : Fin (3^(p+1))) : cell (pos i) = i := Fin.ext (number_trits _ i.isLt)

/-- Wiring.address has list bits below the terminal one, then zeros. -/
theorem address_digit (xs : List Bool) (j : Nat) :
    (Wiring.address xs / 3^j)%3 =
      if h : j < xs.length then (xs[j]).toNat else (decide (j = xs.length)).toNat := by
  induction xs generalizing j with
  | nil =>
    cases j with
    | zero => rfl
    | succ j =>
      have h : 1 < 3^(j+1) := by
        rw [Nat.pow_succ]
        have := Nat.pow_pos (a:=3) (n:=j) (by decide)
        omega
      simp [Wiring.address,Nat.div_eq_of_lt h]
  | cons b xs ih =>
    have hb : b.toNat < 3 := by have := Bool.toNat_le b; omega
    cases j with
    | zero => simp [Wiring.address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    | succ j =>
      rw [Wiring.address,tridiv _ _ hb,ih]
      by_cases h : j < xs.length <;> simp [h]

theorem address_decodes (x : State s) (u : Tag c) (hp : s+c ≤ p) :
    trits (p+1) (Wiring.address (List.ofFn x ++ List.ofFn u)) = ClockROM.address p x u := by
  funext j
  unfold trits
  rw [address_digit]
  by_cases hx : j.val < s
  · have h : j.val < (List.ofFn x ++ List.ofFn u).length := by simp; omega
    have hj : j.val < (List.ofFn x).length := by simp [hx]
    rw [dite_eq_left h,List.getElem_append_left hj,List.getElem_ofFn]
    have e := data_digit x u hp ⟨j.val,hx⟩
    change _ = encoded (x ⟨j.val,hx⟩) at e
    rw [e]
    cases x ⟨j.val,hx⟩ <;> rfl
  by_cases ht : j.val < s+c
  · have h : j.val < (List.ofFn x ++ List.ofFn u).length := by simp [ht]
    have hj : (List.ofFn x).length ≤ j.val := by simp; omega
    rw [dite_eq_left h,List.getElem_append_right hj,List.getElem_ofFn]
    let k : Fin c := ⟨j.val-s,by omega⟩
    have e := tag_digit x u hp k
    have he : (⟨s+k.val,by omega⟩ : Ix p) = j := by
      apply Fin.ext
      simp only [k]
      omega
    rw [he] at e
    rw [e]
    have he' : (⟨j.val-(List.ofFn x).length,by simp; omega⟩ : Fin c) = k := by
      apply Fin.ext
      simp [k]
    rw [he']
    cases u k <;> rfl
  · have h : ¬ j.val < (List.ofFn x ++ List.ofFn u).length := by simp [ht]
    rw [dite_eq_right h,List.length_append,List.length_ofFn,List.length_ofFn]
    by_cases he : j.val = s+c
    · simp [ClockROM.address,wordBit,ClockROM.flip,origin,he,swap01,decode,
        show ¬ s+c < s by omega]
    · have hn : ¬ j.val < s+c+1 := by omega
      simp [ClockROM.address,ClockROM.flip,origin,he,hn,decode]

theorem index_eq (x : State s) (u : Tag c) (hp : s+c ≤ p) :
    (cell (ClockROM.address p x u)).val = Wiring.address (List.ofFn x ++ List.ofFn u) := by
  unfold cell
  rw [← address_decodes x u hp]
  exact number_trits _ (Wiring.address_inside (List.length_ofFn (f:=u))
    (by rw [List.length_ofFn]; omega))

def tag (D : Alphabet Γ c) (g : Γ) : Tag c :=
  fun i => (D.tag g)[i.val]'(by rw [D.tlen]; exact i.isLt)

theorem tag_list (D : Alphabet Γ c) (g : Γ) : List.ofFn (tag D g) = D.tag g := by
  apply List.ext_getElem
  · rw [List.length_ofFn,D.tlen]
  · intro i h h'
    rw [List.getElem_ofFn]
    rfl

theorem tag_inj (D : Alphabet Γ c) : Function.Injective (tag D) := by
  intro g h he
  apply D.inj
  rw [← tag_list,← tag_list D h,he]

def colour (p : Nat) (β : Dye) : Site p → Bool := fun u => β (cell u).val

theorem index_data (x : State s) (D : Alphabet Γ c) (g : Γ)
    (hp : s+c ≤ p) :
    (cell (ClockROM.address p x (tag D g))).val =
      Wiring.address (Bridge.data (num x) ++ D.tag g) := by
  rw [index_eq x _ hp,tag_list,Bridge.data,binary_num]

theorem has_colour {D : Alphabet Γ c} {P : Word Γ s b} {β : Dye}
    (hw : HasWord D P β) (hp : s+c ≤ p) (x : State s) (g : Γ) :
    colour p β (ClockROM.address p x (tag D g)) = true ↔ P.name (num x) = g := by
  unfold colour
  rw [index_data _ _ _ hp]
  exact hw _ _

/-! Query and guarded execution with the global dye, including every
    possible value at sites outside the particular level of the table. -/

theorem real_query (hs : s ≤ t+1) (hp : s+c ≤ p)
    (β : Dye) (a : Tag c) (w z : Bool) (v : Device t p A) :
    realQuery hs a (colour p β) w (z,v) =
      (z ^^ (colour p β (ClockROM.address p (front hs v.1) a) && w),v) := by
  have h := query_eq (colour p β) (wordBit (front hs v.1) a) (s+c+1)
      (by omega) w (z,v.2)
  have hh := congrArg (fun q : Bool × Work p A => (q.1,v.1,q.2)) h
  simp only [query,tap,excursion] at hh
  simp only [realQuery,realVisit_eq]
  exact hh

theorem real_guard (hs : s ≤ t+1) (hp : s+c ≤ p) (β : Dye) (a : Tag c)
    (w z : Bool) (g : Device t p A → Device t p A)
    (hg : ∀ v, g (g v) = v) (hk : ∀ v, front hs (g v).1 = front hs v.1)
    (v : Device t p A) :
    realGuard hs a (colour p β) w g (z,v) =
      (z,if colour p β (ClockROM.address p (front hs v.1) a) && w then g v else v) := by
  unfold realGuard
  rw [real_query hs hp]
  cases z <;> cases h : colour p β (ClockROM.address p (front hs v.1) a) <;> cases w <;>
    simp [pulse,real_query hs hp,hk,h,hg]

theorem query_test {D : Alphabet Γ c} {P : Word Γ s b} {β : Dye}
    (hw : HasWord D P β) (hs : s ≤ t+1) (hp : s+c ≤ p)
    (g : Γ) (w z : Bool) (v : Device t p A) [DecidableEq Γ] :
    realQuery hs (tag D g) (colour p β) w (z,v) =
      (z ^^ (decide (P.name (num (front hs v.1)) = g) && w),v) := by
  have e : colour p β (ClockROM.address p (front hs v.1) (tag D g)) =
      decide (P.name (num (front hs v.1)) = g) :=
    Bool.eq_iff_iff.mpr (by rw [has_colour hw hp,decide_eq_true_eq])
  rw [real_query hs hp,e]

theorem self_test {D : Alphabet Γ c} {P : Word Γ s b} {β : Dye}
    (hw : HasWord D P β) (hs : s ≤ t+1) (hp : s+c ≤ p)
    (g : Γ) (z : Bool) (v : Device t p A) [DecidableEq Γ] :
    realGuard hs (tag D g) (colour p β) true (applyDevice (rom (colour p β))) (z,v) =
      (z,if P.name (num (front hs v.1)) = g then applyDevice (rom (colour p β)) v else v) := by
  rw [real_guard hs hp _ _ _ _ _ (by intro y; simp [applyDevice,rom_twice]) (by intro; rfl)]
  simp only [Bool.and_true,has_colour hw hp]

/-! The same arbitrary dye is a real low-bit ROM letter. -/

def toggle (β : Dye) (u : Sweep.Data p) : Sweep.Data p := fun i => Sweep.low (β i.val) (u i)

def body (u : Sweep.Data (p+1)) (aux : A) : Body p A :=
  (fun i => Ring.encode (u (cell i)),aux)

theorem toggle_body (β : Dye) (u : Sweep.Data (p+1)) (aux : A) :
    body (toggle β u) aux = raw (colour p β) (body u aux) := by
  apply Prod.ext
  · funext i
    simp only [body,toggle,Sweep.low,Ring.encode_decode,raw,colour,colourCell]
    cases β (cell i).val <;> simp [Ring.bitXor]
  · rfl

theorem fire_rom (sz : b = Locality.dim p k r) (taps : Locality.Taps p k)
    (β : Dye) (v : PhysicalRing.Frame p k r) (g : Option Locality.Port) :
    PhysicalRing.fire sz taps β (.heavy g .rom) (PhysicalRing.put sz v) =
      PhysicalRing.put sz (if PhysicalRing.enable v g then
        PhysicalRing.onData v (toggle β) else v) := by
  apply PhysicalRing.ext_wire sz
  intro j
  rw [PhysicalRing.fire_wire,PhysicalRing.put_wire]
  cases j with
  | y => split <;> rfl
  | tape => split <;> rfl
  | cell i hi =>
    cases hi
    · change Locality.guarded g (PhysicalRing.pick (v.data i) false)
        (v.port (g.getD 0)) (PhysicalRing.pick (v.data i) false ^^ β i.val) = _
      unfold Locality.guarded PhysicalRing.enable
      split
      · exact (PhysicalRing.low_bits _ _).1.symm
      · rfl
    · split
      · exact (PhysicalRing.low_bits _ _).2.symm
      · rfl

theorem raw_opcode (sz : b = Locality.dim (p+1) k r)
    (taps : Locality.Taps (p+1) k) (β : Dye) (y : State b) (aux : A) :
    body (PhysicalRing.view sz (PhysicalRing.fire sz taps β (.heavy none .rom) y)).data aux =
      raw (colour p β) (body (PhysicalRing.view sz y).data aux) := by
  have h := fire_rom sz taps β (PhysicalRing.view sz y) none
  rw [PhysicalRing.put_view] at h
  rw [h,PhysicalRing.view_put]
  exact toggle_body _ _ _

/-! The physical digit routes from Locality, as permutations of sites. -/
theorem map_three (l : List Nat) : (l.map (fun i => 3*i)).sum = 3*l.sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Nat.mul_add]

theorem number_sum (u : Fin n → Digit) :
    number n u = ((List.finRange n).map (fun j => digit (u j) * 3^j.val)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [number,ih,List.finRange_succ,List.map_cons,List.sum_cons,← map_three]
    simp only [List.map_map,Function.comp_def,Fin.val_succ,Nat.pow_succ,
      Fin.val_zero,Nat.pow_zero,Nat.mul_one]
    congr 2
    apply List.map_congr_left
    intro i _
    ac_rfl

theorem at_digit (u : Site p) (j : Ix p) :
    (cell u).val / 3^j.val % 3 = digit (u j) := by
  have h : decode ((cell u).val / 3^j.val % 3) = u j := congrFun (pos_cell u) j
  rw [← h,digit_dec _ (Nat.mod_lt _ (by decide))]

def reverse (side : Bool) (u : Site p) : Site p := fun i => u (Locality.mirror i side)

theorem digit_mirror (u : Site p) (side : Bool) :
    Locality.digitMirror (cell u) side = cell (reverse side u) := by
  apply Fin.ext
  unfold Locality.digitMirror
  simp only [Locality.residue,at_digit]
  change ((List.finRange (p+1)).map (fun j => digit (reverse side u j)*3^j.val)).sum %
    3^(p+1) = number _ (reverse side u)
  rw [← number_sum,Nat.mod_eq_of_lt (number_lt _)]

theorem digit_swap (u : Site p) : Locality.digitSwap (cell u) = cell (atZero u) := by
  have e : (fun j : Fin p => atZero u j.succ) = (fun j : Fin p => u j.succ) := by
    funext i
    simp [atZero,Fin.ext_iff]
  have h : (cell u).val/3 = number p (fun j => u j.succ) := by
    simp only [cell,number,Nat.add_mul_div_left _ _ (by decide : 0 < 3),
      Nat.div_eq_of_lt (digit_lt (u 0)),Nat.zero_add]
  have ht : (cell u).val%3 = digit (u 0) := by simpa using at_digit u 0
  have hh : (if digit (u 0) = 0 then 1 else if digit (u 0) = 1 then 0 else 2) =
      digit (atZero u 0) := by
    simp only [atZero,↓reduceIte]
    cases u 0 <;> rfl
  apply Fin.ext
  unfold Locality.digitSwap
  simp only [Locality.residue,h,ht,hh]
  have hh' : (cell (atZero u)).val =
      digit (atZero u 0) + 3*number p (fun j => u j.succ) := by
    change number (p+1) _ = _
    rw [number,e]
  rw [Nat.add_comm,← hh',Nat.mod_eq_of_lt (cell (atZero u)).isLt]

theorem cell_origin : cell (origin : Site p) = Locality.residue (p+1) 0 := by
  have e (n : Nat) : number n (fun _ => .zero) = 0 := by
    induction n with
    | zero => rfl
    | succ m ih => rw [number,ih]; rfl
  apply Fin.ext
  simp only [cell,Locality.residue,Nat.zero_mod]
  exact e _

theorem mirror0 (i : Ix p) : Locality.mirror i false = negIndex i := by
  apply Fin.ext
  unfold Locality.mirror negIndex
  split
  next h => simp [h]
  next h =>
    simp only [Bool.toNat_false,Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]

theorem mirror_next (i : Ix p) :
    Locality.mirror (Locality.mirror i false) true = nextIx i := by
  rw [mirror0]
  apply Fin.ext
  simp only [Locality.mirror,nextIx,negIndex,Fin.val_rev,Bool.toNat_true]
  split <;> split <;> simp only [Fin.val_zero] <;> try omega
  all_goals first
  | rw [show p+1+1-(p+1-i.val) = i.val+1 by omega,Nat.mod_eq_of_lt (by omega)]
  | rw [show p+1+1-(p+1-i.val) = p+1 by omega,Nat.mod_self]
  | rw [Nat.sub_zero,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  | simp_all
  all_goals omega

theorem mirror_prev (i : Ix p) :
    Locality.mirror (Locality.mirror i true) false = prevIx i := by
  have e (j : Ix p) : Locality.mirror j true = nextIx (negIndex j) := by
    rw [← mirror_next,mirror0,negIndex_twice]
  rw [e,mirror0,nextIx,negIndex_twice]
  rfl

theorem mirror_twice (i : Ix p) (side : Bool) :
    Locality.mirror (Locality.mirror i side) side = i := by
  have e (j : Ix p) : Locality.mirror j true = nextIx (negIndex j) := by
    rw [← mirror_next,mirror0,negIndex_twice]
  cases side
  · rw [mirror0,mirror0,negIndex_twice]
  · rw [e,e]
    simp only [nextIx,negIndex_twice,Fin.rev_rev]

theorem digitMirror_twice (hp : 0 < p) (i : Locality.Cell p) (side : Bool) :
    Locality.digitMirror (Locality.digitMirror i side) side = i := by
  cases p with
  | zero => omega
  | succ p =>
    rw [← cell_pos i,digit_mirror,digit_mirror]
    congr 1
    funext j
    simp only [reverse,mirror_twice]

theorem digitSwap_twice (hp : 0 < p) (i : Locality.Cell p) :
    Locality.digitSwap (Locality.digitSwap i) = i := by
  cases p with
  | zero => omega
  | succ p =>
    rw [← cell_pos i,digit_swap,digit_swap]
    congr 1
    funext j
    simp only [atZero]
    split <;> simp

#print axioms pos_cell
#print axioms cell_pos
#print axioms address_digit
#print axioms address_decodes
#print axioms index_eq
#print axioms tag_list
#print axioms index_data
#print axioms has_colour
#print axioms real_query
#print axioms real_guard
#print axioms query_test
#print axioms self_test
#print axioms toggle_body
#print axioms fire_rom
#print axioms raw_opcode
#print axioms number_sum
#print axioms digit_mirror
#print axioms digit_swap
#print axioms cell_origin
#print axioms mirror_next
#print axioms mirror_prev
#print axioms digitMirror_twice
#print axioms digitSwap_twice

end ReturnFocus.RomIndex
