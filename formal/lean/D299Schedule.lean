import D300Final
import D299Bridge
import D299Capacity

/- Use the six-section seed at the remainder selected for this schedule.
   The total width is chosen before the remainder.
   Locality is measured for a single step. -/
namespace ReturnFocus.D299
open ClockCycle Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open Hierarchy (s)
open D300
open scoped Classical
variable {p k b a t T n w r : Nat}

theorem terminal_width {Γ : Type} {c : Nat} {A : Alphabet Γ c} {P : Word Γ w b}
    (hc : Compiled A p P) (hw : Written P) : Target.Realizable (w+b) (w+99) := by
  obtain ⟨β,_,hf,hd⟩ := glue99 hc hw
  exact from_degree hf hd

/-- A single absorption, before fixing the new clock width. -/
theorem direct (h : Root p a t T) (seed : Seed p r a t)
    (hc : initialCost a t ≤ 2^w) (hw : w < s a) :
    Target.Realizable (w+s a+(2*3^p+64+r)) (w+99) := by
  obtain ⟨next,_,compiled⟩ := first h seed hc hw
  rw [← Reduction.width_eq p r,Nat.add_assoc]
  exact terminal_width compiled (written _ _ _ _)

/-- The unchanged table schedule with its own support bound. -/
theorem tables (ha : 5 ≤ a) (hp : 2*a+5 ≤ p) (hr : s a+23+1 ≤ p) :
    ∃ total < 2*s a, ∀ r k b (sz : b = dim p k r) (u : Taps p k) (l : List Op),
      Available a u → Plain l → Compiled dictionary p (code (s a) sz u l) →
      Target.Realizable (total+b) (121+99) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a = 5
    · subst a
      refine ⟨121+s 5,by decide,?_⟩
      intro r k b sz u l hf ho hc
      have cost : tableCost 5 ≤ 2^121 := table_exp 5
      obtain ⟨next,_,he⟩ := rom_step sz u (hf _ (Nat.le_refl _)) (by decide) hp l ho hr cost
      rw [Nat.add_assoc]
      exact terminal_width (.rom _ _ hc (by decide : 121 < s 5) hr he) (written _ _ _ _)
    have eq : s a = 3*s (a-1) := by
      unfold s
      conv => lhs; rw [show a = a-1+1 by omega,Nat.pow_succ]
      omega
    have pos := positive (a-1)
    obtain ⟨total,ht,rest⟩ := ih (a-1) (by omega) (by omega) (by omega) (by omega)
    refine ⟨total+s a, by omega,?_⟩
    intro r k b sz u l hf ho hc
    have cost : tableCost a ≤ 2^(s (a-1)) :=
      Nat.le_trans (table_exp a) (Nat.pow_le_pow_right (by decide) (table_room ha))
    obtain ⟨next,hnext,he⟩ := rom_step sz u (hf _ (Nat.le_refl _)) (by omega) hp l ho hr cost
    have hlt : s (a-1) < s a := by omega
    rw [Nat.add_assoc]
    exact rest _ _ _ (extend sz (s a)) (grow a u) next (hf.grow_lt (by omega))
      hnext (.rom _ _ hc hlt hr he)

theorem long_total (h : Root p a t T) (hp : 510 ≤ p) :
    ∃ total < 2*s a, ∀ r, Seed p r a t →
      Target.Realizable (total+(2*3^p+64+r)) 220 := by
  obtain ⟨d,hd,hlt,hs,hr,hlen⟩ := long_room h hp
  have hp' := h.bounds.2.1
  have pos := positive d
  obtain ⟨total,ht,tail⟩ := tables hd (by omega : 2*d+5 ≤ p) hr
  refine ⟨total+s a,by omega,?_⟩
  intro r seed
  obtain ⟨next,hn,hc⟩ := first h seed hlen (by omega)
  have hf : Available a (SeedLower.Hooks p) := fun j _ => free_initial j p
  rw [← Reduction.width_eq p r,Nat.add_assoc]
  exact tail _ _ _ (extend (Route.sz p r) (s a)) (grow a (SeedLower.Hooks p))
    next (hf.grow_lt hlt) hn hc

theorem short_band (hp : 20 ≤ p) (hu : p < 510)
    (lo : 4*3^p ≤ n) (hi : n < 12*3^p) : Target.Realizable n 298 := by
  obtain ⟨a,t,T,h⟩ := root hp
  obtain ⟨hlen,hlt⟩ := short_capacity h hu
  have hs := h.upper
  obtain ⟨r,he,hr,hc⟩ := fill20 (total:=199+s a) hp lo hi (by omega)
  rw [← he]
  exact direct h (D300Final.seed _ _ _ _ _ h hr hc) hlen hlt

theorem long_band (hp : 510 ≤ p)
    (lo : 4*3^p ≤ n) (hi : n < 12*3^p) : Target.Realizable n 220 := by
  obtain ⟨a,t,T,h⟩ := root (show 20 ≤ p by omega)
  obtain ⟨total,ht,build⟩ := long_total h hp
  have hs := h.upper
  obtain ⟨r,he,hr,hc⟩ := fill20 h.size lo hi (by omega : total < 192*p)
  rw [← he]
  exact build r (D300Final.seed _ _ _ _ _ h hr hc)

theorem band_index {q : Nat} (lo : 4*3^q ≤ n) :
    ∃ p, q ≤ p ∧ 4*3^p ≤ n ∧ n < 12*3^p := by
  have h1 : 0 < 3^q := Nat.pow_pos (by decide)
  obtain ⟨p,hl,hh⟩ := Hierarchy.sandwich (B:=4) (N:=n) (by decide) (by omega)
  have hp : q ≤ p := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show p+1 ≤ q by omega)
    omega
  rw [Nat.pow_succ] at hh
  exact ⟨p,hp,hl,by omega⟩

theorem below_index {q : Nat} (hl : 4*3^p ≤ n) (hi : n < 4*3^q) : p < q := by
  apply Nat.lt_of_not_ge
  intro h
  exact Nat.not_le_of_lt hi (Nat.le_trans
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 3) h)) hl)

theorem middle (lo : 4*3^20 ≤ n) (hi : n < 4*3^510) : Target.Realizable n 298 := by
  obtain ⟨p,hp,hl,hh⟩ := band_index lo
  exact short_band hp (below_index hl hi) hl hh

theorem upper (lo : 4*3^510 ≤ n) : Target.Realizable n 220 := by
  obtain ⟨p,hp,hl,hh⟩ := band_index lo
  exact long_band hp hl hh

#check terminal_width
#check direct
#check tables
#check long_total
#check short_band
#check long_band
#check band_index
#check below_index
#check middle
#check upper
#print axioms terminal_width
#print axioms direct
#print axioms tables
#print axioms long_total
#print axioms short_band
#print axioms long_band
#print axioms band_index
#print axioms below_index
#print axioms middle
#print axioms upper
end ReturnFocus.D299
