import BridgeSeedClosed

/- The four-part seeds. Keep the support and clock width separate until
   after the chosen dimension has been expressed as a sum. -/
namespace ReturnFocus.D299
open ClockCycle Bridge Locality Assembler SeedLower BridgeSeed
open scoped Classical
variable {n d D p P H w r : Nat}

theorem from_degree {f : State n → State n} (hf : Full f (2^n)) (hd : Degree f d) :
    Target.Realizable n d :=
  ⟨f,⟨hf.bijective,(fun _ => false),hf.reaches _⟩,Target.essential hd⟩

theorem relax (h : Target.Realizable n d) (hd : d ≤ D) : Target.Realizable n D := by
  obtain ⟨f,hf,hi⟩ := h
  exact ⟨f,hf,fun i => Nat.le_trans (hi i) hd⟩

theorem addition (n : Nat) : Target.Realizable n n := by
  apply from_degree (increment_full n)
  intro i
  refine ⟨List.finRange n,by simp,?_⟩
  intro x y h
  have he : x = y := funext fun j => h j (List.mem_finRange j)
  rw [he]

theorem fits300 : Fits 4 11 74 := by unfold Fits; decide

theorem low_seed (cap : Fits P H w) (hp : 4 ≤ p) (hu : p ≤ P) (hr : r < 10*3^p) :
    Target.Realizable (w+(2*3^p+64+r)) (w+119) := by
  have hc : 64+r ≤ 16*3^p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
    omega
  obtain ⟨h,hh,hh',_⟩ := SeedIndex.regular (64+r) (3^p-1)
  obtain ⟨h1,h2⟩ := fit cap (by omega) hu hr hh' (grouped hc)
  let β : Dye := fun _ => false
  have hf := cycle (compatible hc) hh h1 h2 β
  rw [← Reduction.width_eq p r]
  exact from_degree hf (combined _ _ _ _ _)

theorem low_band (cap : Fits P H w) (hp : 4 ≤ p) (hu : p ≤ P)
    (lo : w+(2*3^p+64) ≤ n) (hi : n < w+(12*3^p+64)) :
    Target.Realizable n (w+119) := by
  let r := n-(w+(2*3^p+64))
  have he : n = w+(2*3^p+64+r) := by unfold r; omega
  rw [he]
  exact low_seed cap hp hu (by unfold r; omega)

theorem at300 : Target.Realizable 300 193 :=
  low_seed (p:=4) (r:=0) fits300 (by decide) (by decide) (by decide)

theorem standard_seed (cap : Fits P H w) (hp : 7 ≤ p) (hu : p ≤ P)
    (hr : r < 10*3^p) : Target.Realizable (w+(2*3^p+64+r)) (w+99) := by
  have hc : 10*3^p < 16*(2*3^p/3-64) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
    omega
  let a := Carry.baseAssign p r hr hc
  obtain ⟨h,hh,hh',_⟩ := SeedIndex.regular (64+r) (3^p-1)
  have ha : Compatible a (hardware p r) := ⟨fun _ _ _ => rfl,
    fun β => SeedRing.seed_ring hr hc (Hooks p) β⟩
  obtain ⟨h1,h2⟩ := fit cap (by omega) hu hr hh' a
  let β : Dye := fun _ => false
  have hf := cycle ha hh h1 h2 β
  rw [original] at hf
  have hw : Written (make w (hardware p r) .nop (Pitch.stream hr hc h)) :=
    ⟨machine (Route.sz p r) (Hooks p) id,rfl⟩
  rw [← Reduction.width_eq p r]
  exact from_degree hf (degree99 hw β)

theorem standard_band (cap : Fits P H w) (hw : w+64 ≤ 2*3^7)
    (lo : 4*3^7 ≤ n) (hi : n < 12*3^P) : Target.Realizable n (w+99) := by
  obtain ⟨p,hl,hh⟩ := Hierarchy.sandwich (B:=4) (N:=n) (by decide) (by omega)
  have hp : 7 ≤ p := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show p+1 ≤ 7 by omega)
    omega
  have hu : p ≤ P := by
    apply Classical.byContradiction
    intro h
    have hj := Nat.pow_le_pow_right (by decide : 0 < 3) (show P+1 ≤ p by omega)
    rw [Nat.pow_succ] at hj
    omega
  rw [Nat.pow_succ] at hh
  have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
  let r := n-(w+(2*3^p+64))
  have he : n = w+(2*3^p+64+r) := by unfold r; omega
  rw [he]
  exact standard_seed cap hp hu (by unfold r; omega)

theorem below20 (hn : n < 4*3^20) : Target.Realizable n 299 := by
  by_cases h : n ≤ 299
  · exact relax (addition n) h
  by_cases he : n = 300
  · subst n
    exact relax at300 (by decide)
  by_cases h4 : n < 1111
  · exact relax (low_band fits4 (p:=4) (by decide) (by decide) (by omega) (by omega)) (by decide)
  by_cases h5 : n < 3080
  · exact relax (low_band fits7 (p:=5) (by decide) (by decide) (by omega) (by omega)) (by decide)
  by_cases h6 : n < 8912
  · exact relax (low_band fits7 (p:=6) (by decide) (by decide) (by omega) (by omega)) (by decide)
  exact standard_band fits19 (by decide) (by omega) (by omega)

#check from_degree
#check relax
#check addition
#check fits300
#check low_seed
#check low_band
#check at300
#check standard_seed
#check standard_band
#check below20
#print axioms from_degree
#print axioms relax
#print axioms addition
#print axioms fits300
#print axioms low_seed
#print axioms low_band
#print axioms at300
#print axioms standard_seed
#print axioms standard_band
#print axioms below20
end ReturnFocus.D299
