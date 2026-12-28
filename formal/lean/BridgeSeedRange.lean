import BridgeSeedWord

/- A uniform bound from the exact four-part length, independent of
   address decoding. Each fit test is a fixed integer comparison. -/
namespace ReturnFocus.BridgeSeed
open ClockCycle Locality Bridge Assembler SeedLower
open ShearIndex (Assign)
variable {p P r h H s n d : Nat}

def Fits (P H s : Nat) : Prop :=
  let M := 3^P
  let U := 2^(2*H+2*P+25)
  let A := (M+(12*M+64))*2^(2*H)+1
  2*(12*M+64) < 2^(H+1) ∧ A + 3 ≤ 2^s ∧
  1+M*U+M*(2^(2*P)*U)+A*2^(2*P+21)+M*U ≤ 2^s

theorem fits19 : Fits 19 34 200 := by unfold Fits; decide
theorem fits7 : Fits 7 15 100 := by unfold Fits; decide
theorem fits4 : Fits 4 11 75 := by unfold Fits; decide

theorem fit (cap : Fits P H s) (hp : 1 ≤ p) (hu : p ≤ P) (hr : r < 10*3^p)
    (hh : 2^h ≤ 2*Route.n p r) (a : Assign p r) :
    (Pitch.leaves p r h).length + 3 ≤ 2^s ∧ (stream a h).length ≤ 2^s := by
  obtain ⟨hc,hs,hb⟩ := cap
  have ht : 3^1 ≤ 3^p := Nat.pow_le_pow_right (by decide) hp
  have hm := Nat.pow_le_pow_right (by decide : 0 < 3) hu
  have hl : 0 < 3^p-1 := by omega
  have hj : 3^p-1 ≤ Pitch.span p := Nat.le_trans (Nat.sub_le _ _) (ternary_bound _)
  have hh' : h ≤ H := by
    have ha : 2^h < 2^(H+1) := by
      unfold Route.n Carry.size Carry.rest at hh
      omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ha)
  have hx : 3^p-1+SeedIndex.core (64+r) (3^p-1) ≤ 3^P+(12*3^P+64) := by
    unfold SeedIndex.core
    omega
  have ha := Nat.add_le_add_right (Nat.mul_le_mul hx
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*h ≤ 2*H by omega))) 1
  constructor
  · rw [Pitch.leaves,SeedIndex.word_length,SeedIndex.width_two]
    exact Nat.le_trans (Nat.add_le_add_right ha _) hs
  · rw [stream,SeedIndex.expanded_length Op.ring Op.nop h _ _ hl hj
        (ShearIndex.job_length a h hr) (SeedV.length hr),
        Nat.sub_add_cancel (by omega : 1 ≤ 3^p),ShearIndex.jobWidth_two,
        SeedIndex.width_two,SeedV.width_two]
    have hhU := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*h+2*p+25 ≤ 2*H+2*P+25 by omega)
    have he := Nat.mul_le_mul (show 3^p-1 ≤ 3^P by omega) hhU
    have hv := Nat.mul_le_mul hm (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*p ≤ 2*P by omega)) hhU)
    have hw := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*p+21 ≤ 2*P+21 by omega))
    exact Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left he 1) hv) hw) he) hb

theorem realize {f : State n → State n} (hf : Full f (2^n))
    (hd : Degree f d) (hc : d ≤ 300) : Target.Realizable n 300 :=
  ⟨f,⟨hf.bijective,(fun _ => false),hf.reaches _⟩,
    fun i => Nat.le_trans (Target.essential hd i) hc⟩

theorem published (hp : 7 ≤ p) (hu : p ≤ 19) (hr : r < 10*3^p) :
    Target.Realizable (200+(2*3^p+64+r)) 300 := by
  have hc : 10*3^p < 16*(2*3^p/3-64) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
    omega
  let a := Carry.baseAssign p r hr hc
  obtain ⟨h,hh,hh',_⟩ := SeedIndex.regular (64+r) (3^p-1)
  have ha : Compatible a (hardware p r) := ⟨fun _ _ _ => rfl,
    fun β => SeedRing.seed_ring hr hc (Hooks p) β⟩
  obtain ⟨h1,h2⟩ := fit fits19 (by omega) hu hr hh' a
  let β : Dye := fun _ => false
  have hf := cycle ha hh h1 h2 β
  rw [original] at hf
  have hw : Written (make 200 (hardware p r) .nop (Pitch.stream hr hc h)) :=
    ⟨machine (Route.sz p r) (Hooks p) id,rfl⟩
  rw [← Reduction.width_eq p r]
  exact realize hf (degree99 hw β) (by decide)

theorem published_range (n : Nat) (lo : 4*3^7 ≤ n) (hi : n < 12*3^19) :
    Target.Realizable n 300 := by
  obtain ⟨p,hl,hh⟩ := Hierarchy.sandwich (B:=4) (N:=n) (by decide) (by omega)
  have hp : 7 ≤ p := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show p+1 ≤ 7 by omega)
    omega
  have hu : p ≤ 19 := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 20 ≤ p by omega)
    omega
  rw [Nat.pow_succ] at hh
  have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
  let r := n-(200+(2*3^p+64))
  have he : n = 200+(2*3^p+64+r) := by unfold r; omega
  rw [he]
  exact published hp hu (by unfold r; omega)

#check published
#check published_range
#print axioms fit
#print axioms published
#print axioms published_range
end ReturnFocus.BridgeSeed

