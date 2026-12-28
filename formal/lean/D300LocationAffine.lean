import D300Short

/- Two variable streams per address. Two spare high bits allow both
   streams to be shifted by up to two places when a visit is tested. -/
namespace ReturnFocus.D300Location
open Formula (Bits)
open D300 (Root scanWidth)
open D300Formula (Raw signed)
open D300Cert (Within)
open D300Digits (Short lt4 le4 eq4)
variable {p a n t T : Nat} {R S : Bits n → Prop} {u v x y : Bits n → Nat}

def Affine (R : Bits n → Prop) (p : Nat) (v : Bits n → Nat) : Prop :=
  ∃ X Y : Bits n → Nat, Raw X ∧ Raw Y ∧
    (∀ x, R x → X x < 2^(scanWidth p - 2) ∧ Y x < 2^(scanWidth p - 2)) ∧
    ∃ sx sy : Bool, ∃ c : Int, ∀ x, R x →
      (v x : Int) = signed sx (X x) + signed sy (Y x) + c

theorem ternary_width (p : Nat) : 3^p ≤ 2^((7*p+3)/4) := by
  have h := Nat.pow_le_pow_left (by decide : 3^4 ≤ 2^7) p
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7*p ≤ (7*p+3)/4 * 4)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 4] at h
  rw [Nat.pow_mul 2 ((7*p+3)/4)] at h'
  rw [Nat.pow_mul] at h
  by_cases e : 2^((7*p+3)/4) < 3^p
  · exact ((Nat.not_le_of_lt (Nat.pow_lt_pow_left e (by decide : 4 ≠ 0)))
      (Nat.le_trans h h')).elim
  omega

theorem spare_width (p : Nat) : 128 * 3^p < 2^(scanWidth p - 2) := by
  have := ternary_width p
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  rw [show scanWidth p - 2 = (7*p+3)/4+8 by unfold scanWidth; omega,Nat.pow_add]
  omega

theorem signed_not (s : Bool) (k : Nat) : signed (!s) k = -signed s k := by
  cases s <;> simp [signed]

theorem Affine.mono (h : Affine R p u) (hs : ∀ x, S x → R x) : Affine S p u := by
  obtain ⟨X,Y,hx,hy,hb,sx,sy,c,he⟩ := h
  exact ⟨X,Y,hx,hy,fun x r => hb x (hs x r),sx,sy,c,fun x r => he x (hs x r)⟩

theorem Affine.congr (h : Affine R p u) (he : ∀ x, R x → u x = v x) : Affine R p v := by
  obtain ⟨X,Y,hx,hy,hb,sx,sy,c,e⟩ := h
  exact ⟨X,Y,hx,hy,hb,sx,sy,c,fun x r => by rw [← he x r,e x r]⟩

theorem Affine.const (c : Nat) : Affine R p (fun _ => c) := by
  refine ⟨fun _ => 0,fun _ => 0,Raw.constant _,Raw.constant _,
    fun _ _ => ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩,false,false,c,?_⟩
  intro _ _
  simp [signed]

theorem Affine.raw (hu : Raw u) (hb : ∀ x, R x → u x < 2^(scanWidth p-2)) :
    Affine R p u := by
  refine ⟨u,fun _ => 0,hu,Raw.constant _,fun x r => ⟨hb x r,Nat.two_pow_pos _⟩,
    false,false,0,?_⟩
  intro _ _
  simp [signed]

theorem Affine.ofSmall (hu : Raw u) (hb : ∀ x, R x → u x ≤ 128*3^p) : Affine R p u :=
  raw hu (fun x r => Nat.lt_of_le_of_lt (hb x r) (spare_width p))

theorem Affine.pair (hx : Raw x) (hy : Raw y)
    (hb : ∀ i, R i → x i ≤ 128*3^p ∧ y i ≤ 128*3^p)
    (sx sy : Bool) (c : Int)
    (he : ∀ i, R i → (v i : Int) = signed sx (x i) + signed sy (y i) + c) :
    Affine R p v :=
  ⟨x,y,hx,hy,fun i h => ⟨Nat.lt_of_le_of_lt (hb i h).1 (spare_width p),
    Nat.lt_of_le_of_lt (hb i h).2 (spare_width p)⟩,sx,sy,c,he⟩

theorem Affine.shift (h : Affine R p u) (d : Int)
    (he : ∀ x, R x → (v x : Int) = (u x : Int) + d) : Affine R p v := by
  obtain ⟨X,Y,hx,hy,hb,sx,sy,c,e⟩ := h
  refine ⟨X,Y,hx,hy,hb,sx,sy,c+d,?_⟩
  intro x r
  rw [he x r,e x r,Int.add_assoc]

theorem Affine.add_const (h : Affine R p u) (d : Nat) :
    Affine R p (fun x => u x+d) := h.shift d (fun _ _ => by omega)

theorem Affine.sub_const (h : Affine R p u) (d : Nat) (hd : ∀ x, R x → d ≤ u x) :
    Affine R p (fun x => u x-d) := h.shift (-d : Int) (fun x r => by have := hd x r; omega)

theorem Affine.const_sub (h : Affine R p u) (d : Nat) (hd : ∀ x, R x → u x ≤ d) :
    Affine R p (fun x => d-u x) := by
  obtain ⟨X,Y,hx,hy,hb,sx,sy,c,e⟩ := h
  refine ⟨X,Y,hx,hy,hb,!sx,!sy,(d : Int)-c,?_⟩
  intro x r
  dsimp only
  have := hd x r
  have := e x r
  rw [signed_not,signed_not]
  omega

theorem short_of_spare (hu : Raw u) (hb : ∀ x, R x → u x < 2^(scanWidth p - 2)) :
    Short R p u :=
  ⟨hu,fun x hx => Nat.lt_of_lt_of_le (hb x hx)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩

theorem Affine.lt (hu : Affine R p u) (hv : Affine R p v) (h : Root p a t T) :
    Within R (6+4*t) (fun x => u x < v x) := by
  obtain ⟨X,Y,hx,hy,hb,sx,sy,c,e⟩ := hu
  obtain ⟨U,V,hU,hV,hb',su,sv,d,e'⟩ := hv
  apply (lt4 h (short_of_spare hx (fun i r => (hb i r).1))
    (short_of_spare hy (fun i r => (hb i r).2))
    (short_of_spare hU (fun i r => (hb' i r).1))
    (short_of_spare hV (fun i r => (hb' i r).2)) sx sy (!su) (!sv) (c-d)).congr
  intro i r
  rw [signed_not,signed_not]
  have := e i r
  have := e' i r
  omega

theorem Affine.le (hu : Affine R p u) (hv : Affine R p v) (h : Root p a t T) :
    Within R (6+4*t) (fun x => u x ≤ v x) :=
  (hv.lt hu h).neg.congr (fun _ _ => Nat.not_lt)

theorem Affine.eq (hu : Affine R p u) (hv : Affine R p v) (h : Root p a t T) :
    Within R (7+4*t) (fun x => u x = v x) := by
  apply (((hu.le hv h).and (hv.le hu h)).raise (show 6+4*t+1 ≤ 7+4*t by omega)).congr
  intro _ _
  omega

theorem Affine.lt_const (hu : Affine R p u) (h : Root p a t T) (c : Nat) :
    Within R (6+4*t) (fun x => u x < c) := hu.lt (const c) h

theorem Affine.le_const (hu : Affine R p u) (h : Root p a t T) (c : Nat) :
    Within R (6+4*t) (fun x => u x ≤ c) := hu.le (const c) h

theorem Affine.eq_const (hu : Affine R p u) (h : Root p a t T) (c : Nat) :
    Within R (7+4*t) (fun x => u x = c) := hu.eq (const c) h

#check Affine
#check Affine.ofSmall
#check Affine.pair
#check Affine.shift
#check Affine.lt
#check Affine.eq
#print axioms ternary_width
#print axioms spare_width
#print axioms signed_not
#print axioms Affine.mono
#print axioms Affine.congr
#print axioms Affine.const
#print axioms Affine.raw
#print axioms Affine.ofSmall
#print axioms Affine.pair
#print axioms Affine.shift
#print axioms Affine.add_const
#print axioms Affine.sub_const
#print axioms Affine.const_sub
#print axioms short_of_spare
#print axioms Affine.lt
#print axioms Affine.le
#print axioms Affine.eq
#print axioms Affine.lt_const
#print axioms Affine.le_const
#print axioms Affine.eq_const
end ReturnFocus.D300Location