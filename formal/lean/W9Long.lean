import D243Physical

/- Retain the physical name at every address of the final ROM output.
   The table schedule fixes its total width before the suffix is chosen. -/
namespace ReturnFocus.W9Long
open ClockCycle Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open Hierarchy (s)
open D300
open D243 (PhysicalCycle)
open scoped Classical
variable {p k r b a t T m w : Nat}

/-- Carry the exact padded output of this ROM step into the next stage. -/
theorem table_step (sz : b = dim p k r) (u : Taps p k) (l : List Op)
    (hf : Available a u) (ho : Plain l) (hc : Compiled dictionary p (code (s a) sz u l))
    (ha : 0 < a) (hp : 2*a+5 ≤ p) (hr : s a+23+1 ≤ p)
    (cost : tableCost a ≤ 2^w) (hlt : w < s a) :
    ∃ next : List Op, Plain next ∧
      Compiled dictionary p (code w (extend sz (s a)) (grow a u) next) := by
  obtain ⟨next,hn,he⟩ := rom_step sz u (hf _ (Nat.le_refl _)) ha hp l ho hr cost
  exact ⟨next,hn,.rom _ _ hc hlt hr he⟩

/-- Glue the colors once and pack that same word and color. -/
theorem terminal (sz : b = dim p k r) (u : Taps p k) (l : List Op)
    (hc : Compiled dictionary p (code 121 sz u l)) :
    PhysicalCycle (121+b) 121 := by
  obtain ⟨β,_,hf,_⟩ := glue99 hc (written 121 sz u l)
  exact D243.pack_cycle sz u (code 121 sz u l) rfl β hf

theorem tables (ha : 5 ≤ a) (hp : 2*a+5 ≤ p) (hr : s a+23+1 ≤ p) :
    ∃ total < 2*s a, ∀ r k b (sz : b = dim p k r) (u : Taps p k) (l : List Op),
      Available a u → Plain l → Compiled dictionary p (code (s a) sz u l) →
      PhysicalCycle (total+b) 121 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a = 5
    · subst a
      refine ⟨121+s 5,by decide,?_⟩
      intro r k b sz u l hf ho hc
      have cost : tableCost 5 ≤ 2^121 := table_exp 5
      obtain ⟨next,_,compiled⟩ :=
        table_step sz u l hf ho hc (by decide) hp hr cost (by decide)
      rw [Nat.add_assoc]
      exact terminal _ _ next compiled
    have eq : s a = 3*s (a-1) := by
      unfold s
      conv => lhs; rw [show a = a-1+1 by omega,Nat.pow_succ]
      omega
    have pos := positive (a-1)
    obtain ⟨total,ht,rest⟩ := ih (a-1) (by omega) (by omega) (by omega) (by omega)
    refine ⟨total+s a,by omega,?_⟩
    intro r k b sz u l hf ho hc
    have cost : tableCost a ≤ 2^(s (a-1)) :=
      Nat.le_trans (table_exp a) (Nat.pow_le_pow_right (by decide) (table_room ha))
    obtain ⟨next,hn,compiled⟩ :=
      table_step sz u l hf ho hc (by omega) hp hr cost (by omega)
    rw [Nat.add_assoc]
    exact rest _ _ _ (extend sz (s a)) (grow a u) next (hf.grow_lt (by omega)) hn compiled

theorem long_total (h : Root p a t T) (hp : 510 ≤ p) :
    ∃ total < 2*s a, ∀ r, Seed p r a t →
      PhysicalCycle (total+(2*3^p+64+r)) 121 := by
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

/-- The lower endpoint is measured after reserving the three phase bits. -/
theorem upper (lo : 4*3^510 ≤ m) : PhysicalCycle m 121 := by
  obtain ⟨p,hp,hl,hh⟩ := D299.band_index lo
  obtain ⟨a,t,T,h⟩ := root (show 20 ≤ p by omega)
  obtain ⟨total,ht,build⟩ := long_total h hp
  have hs := h.upper
  obtain ⟨r,he,hr,hc⟩ := fill20 h.size hl hh (by omega : total < 192*p)
  rw [← he]
  exact build r (D300Final.seed p r a t T h hr hc)

#check rom_step
#check Compiled.rom
#check written
#check glue99
#check D243.PhysicalCycle
#check D243.pack_cycle
#check table_exp
#check table_room
#check Available.grow_lt
#check long_room
#check first
#check D299.band_index
#check root
#check fill20
#check D300Final.seed
#print axioms rom_step
#print axioms Compiled.rom
#print axioms written
#print axioms glue99
#print axioms D243.PhysicalCycle
#print axioms D243.pack_cycle
#print axioms table_exp
#print axioms table_room
#print axioms Available.grow_lt
#print axioms long_room
#print axioms first
#print axioms D299.band_index
#print axioms root
#print axioms fill20
#print axioms D300Final.seed

#check table_step
#check terminal
#check tables
#check long_total
#check upper
#print axioms table_step
#print axioms terminal
#print axioms tables
#print axioms long_total
#print axioms upper
end ReturnFocus.W9Long
