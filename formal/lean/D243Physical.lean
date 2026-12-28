import D299Schedule

/- Extract the terminal program with its address map and common dye.
   No phase split is assumed here. -/
namespace ReturnFocus.D243
open ClockCycle Locality Bridge Assembler SeedLower BridgeSeed PhysicalRing Dispatch
open Hierarchy (s)
open scoped Classical
variable {p k r b w m a t T : Nat}

/-- Exactly m old coordinates, of which w are the clock. The witness
    contains a physical Op at every address, including padding. -/
def PhysicalCycle (m w : Nat) : Prop :=
  ∃ p k r b : Nat, m = w+b ∧
    ∃ (sz : b = dim p k r) (u : Taps p k) (name : Fin (2^w) → Op) (β : Dye),
      Full (net (interp (program sz u id name) β)) (2^(w+b))

theorem pack_cycle (sz : b = dim p k r) (u : Taps p k) (P : Word Op w b)
    (he : P.act = (machine sz u id).act) (β : Dye)
    (hf : Full (net (interp P β)) (2^(w+b))) : PhysicalCycle (w+b) w := by
  refine ⟨p,k,r,b,rfl,sz,u,P.name,β,?_⟩
  have same : program sz u id P.name = P := by
    cases P
    simp only [program] at *
    rw [he]
  rw [same]
  exact hf

theorem standard_cycle (hp : 7 ≤ p) (hu : p ≤ 19) (hr : r < 10*3^p) :
    PhysicalCycle (200+(2*3^p+64+r)) 200 := by
  have hc : 10*3^p < 16*(2*3^p/3-64) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
    omega
  let assign := Carry.baseAssign p r hr hc
  obtain ⟨h,hh,hh',_⟩ := SeedIndex.regular (64+r) (3^p-1)
  have ha : Compatible assign (hardware p r) := ⟨fun _ _ _ => rfl,
    fun β => SeedRing.seed_ring hr hc (Hooks p) β⟩
  obtain ⟨h1,h2⟩ := fit fits19 (by omega) hu hr hh' assign
  let β : Dye := fun _ => false
  have hf := cycle ha hh h1 h2 β
  rw [← Reduction.width_eq p r]
  exact pack_cycle (Route.sz p r) (Hooks p)
    (make 200 (hardware p r) .nop (stream assign h)) rfl β hf

theorem first_cycle (h : D300.Root p a t T) (seed : D300.Seed p r a t)
    (hc : D300.initialCost a t ≤ 2^w) (hw : w < s a) :
    PhysicalCycle (w+s a+(2*3^p+64+r)) w := by
  obtain ⟨next,_,compiled⟩ := D300.first h seed hc hw
  obtain ⟨β,_,hf,_⟩ := glue99 compiled (D300.written _ _ _ _)
  rw [← Reduction.width_eq p r,Nat.add_assoc]
  exact pack_cycle _ _ (D300.code w _ _ next) rfl β hf

theorem standard (lo : 4*3^7 ≤ m) (hi : m < 4*3^20) : PhysicalCycle m 200 := by
  obtain ⟨p,hp,hl,hh⟩ := D299.band_index lo
  have hu : p ≤ 19 := by have := D299.below_index hl hi; omega
  have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
  let r := m-(200+(2*3^p+64))
  have he : m = 200+(2*3^p+64+r) := by unfold r; omega
  rw [he]
  exact standard_cycle hp hu (by unfold r; omega)

theorem short (lo : 4*3^20 ≤ m) (hi : m < 4*3^510) : PhysicalCycle m 199 := by
  obtain ⟨p,hp,hl,hh⟩ := D299.band_index lo
  obtain ⟨a,t,T,h⟩ := D300.root hp
  obtain ⟨hlen,hlt⟩ := D299.short_capacity h (D299.below_index hl hi)
  have hs := h.upper
  obtain ⟨r,he,hr,hc⟩ := D300.fill20 (total:=199+s a) hp hl hh (by omega)
  rw [← he]
  exact first_cycle h (D300Final.seed _ _ _ _ _ h hr hc) hlen hlt

#check PhysicalCycle
#print axioms PhysicalCycle

#check pack_cycle
#check standard_cycle
#check first_cycle
#check standard
#check short
#print axioms pack_cycle
#print axioms standard_cycle
#print axioms first_cycle
#print axioms standard
#print axioms short
end ReturnFocus.D243
