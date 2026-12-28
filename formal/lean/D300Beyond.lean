import D300Interface

/- A hybrid proof. Use the published four-region word with its own
   reader for exactly one transition. Recover the actual padded list
   from the next word, then use D300 ROM stages down to width 121. -/
namespace ReturnFocus.D300
open ClockCycle
open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open ReturnFocus.Hierarchy
open scoped Classical
variable {p k r a b n t T : Nat}

theorem full_list {m : Nat} (hm : 0 < m) (f : Fin m → Op)
    (hv : ∀ i, legal (f i)) (hz : ∀ i, f i = .ring ↔ i.val = 0) :
    ∃ tail, Plain tail ∧ List.ofFn f = Op.ring :: tail := by
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨List.ofFn (fun i : Fin m => f i.succ),?_,?_⟩
    · intro g hg
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      exact ⟨fun h => Nat.succ_ne_zero i.val ((hz i.succ).mp h),hv _⟩
    · rw [List.ofFn_succ,(hz 0).mpr rfl]

/-- Recognition preserves the whole name function, including nop padding. -/
theorem recognize {K : Nat} {P : Word Op (s a) b}
    (h : Reduction.tracked (layout K) p r a P) :
    ∃ k, ∃ (sz : b = dim p k r) (u : Taps p k) (tail : List Op),
      Available a u ∧ Plain tail ∧ P = code (s a) sz u tail := by
  obtain ⟨_,hv,hz,k,sz,u,hact,hready⟩ := h
  obtain ⟨tail,hplain,eq⟩ := full_list (Nat.two_pow_pos _) P.name hv hz
  refine ⟨k,sz,u,tail,hready.1,hplain,?_⟩
  have en : P.name = (code (s a) sz u tail).name := by
    funext i
    change P.name i = (Op.ring :: tail)[i.val]?.getD .nop
    rw [← eq]
    simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some]
  exact congr (congrArg (Word.mk (s:=s a) (b:=b)) en) hact

/-- This cutoff is on p, the exponent in the number of cells.
    The dimension cutoff 4*3^cutoff is kept symbolic. -/
def cutoff := s 109 / 32 + 1

theorem cutoff_large : 20 ≤ cutoff ∧ lower 32 0 23 ≤ cutoff := by
  unfold cutoff lower threshold s
  omega

theorem cutoff_exponent (h : Root p a t T) (hp : cutoff ≤ p) : 110 ≤ a := by
  have hl := h.lower
  by_cases ha : a ≤ 109
  · have hsmall : s a ≤ s 109 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)
    unfold cutoff at hp
    omega
  omega

theorem hybrid_chain (h : Root p a t T) (hp : cutoff ≤ p) :
    ∃ total < 2*s a, ∀ r, r < 10*3^p → 10*3^p < 16*(2*3^p/3-64) →
      Target.Realizable (total+(2*3^p+64+r)) 300 := by
  have ha := cutoff_exponent h hp
  have period := h.bounds.2.1
  have hs := h.upper
  have ratio : s a = 243*s (a-5) := by
    unfold s
    conv => lhs; rw [show a = a-5+5 by omega,Nat.pow_add]
    omega
  have storage : s (a-5)+23+1 ≤ p := by omega
  have room : budget (Synthesis.charge LastClock.H) a ≤ 2^(s (a-5)) :=
    Nat.pow_le_pow_right (by decide) (HamiltonianAudit.room a ha)
  obtain ⟨total,ht,build⟩ := rom_chain (by omega : 5 ≤ a-5) (by omega : 2*(a-5)+5 ≤ p) storage
  have pos := positive (a-5)
  refine ⟨total+s a,by omega,?_⟩
  intro r hr hc
  obtain ⟨P,hp',cp⟩ := LastClock.large_seed (Nat.le_trans cutoff_large.2 hp)
    h.lower (by omega) hr hc
  obtain ⟨Q,hq,he⟩ := LastClock.step LastClock.H p r a _ P hp'
    (by omega) period (s (a-5)) room
  have smaller : s (a-5) < s a := by omega
  have cq : Compiled dictionary p Q := by
    rcases he with h'|⟨fit,h'⟩
    · exact .formula _ _ cp smaller h'
    · exact .rom _ _ cp smaller fit h'
  obtain ⟨k,sz,u,tail,hf,ho,eq⟩ := recognize (P:=Q) (hq.2 rfl storage)
  rw [eq] at cq
  rw [Nat.add_assoc]
  exact build r k _ sz u tail hf ho cq

/-- Threshold-independent selection prevents reduction of an enormous
    power at the large-dimension boundary. -/
theorem interval {q : Nat} (hn : 4*3^q ≤ n) :
    ∃ p, q ≤ p ∧ 4*3^p ≤ n ∧ n < 12*3^p := by
  have hpos : 1 ≤ 3^q := Nat.pow_pos (by decide)
  obtain ⟨p,h1,h2⟩ := sandwich (B:=4) (N:=n) (by decide) (by omega)
  have h : q ≤ p := by
    by_cases h' : p+1 ≤ q
    · have := Nat.pow_le_pow_right (by decide : 0 < 3) h'
      omega
    omega
  rw [Nat.pow_succ] at h2
  exact ⟨p,h,h1,by omega⟩

theorem beyond_interval (hp : cutoff ≤ p) (lo : 4*3^p ≤ n) (hi : n < 12*3^p) :
    Target.Realizable n 300 := by
  have hp20 := Nat.le_trans cutoff_large.1 hp
  obtain ⟨a,t,T,h⟩ := root hp20
  obtain ⟨total,ht,build⟩ := hybrid_chain h hp
  have hs := h.upper
  obtain ⟨r,hr,hr1,hr2⟩ := fill20 hp20 lo hi (by omega : total < 192*p)
  rw [← hr]
  exact build r hr1 hr2

theorem beyond (hn : 4*3^cutoff ≤ n) : Target.Realizable n 300 := by
  obtain ⟨p,hp,lo,hi⟩ := interval hn
  exact beyond_interval hp lo hi

def BandSeed :=
  ∀ p r a t T, Root p a t T → p < cutoff → r < 10*3^p →
    10*3^p < 16*(2*3^p/3-64) → Seed p r a t

def BandFormula (D : Depth) :=
  ∀ p r a t T, Root p a t T → p < cutoff → r < 10*3^p →
    10*3^p < 16*(2*3^p/3-64) → FormulaSeed D p r a t

theorem band_suffices (h : BandSeed) (hn : 4*3^20 ≤ n) : Target.Realizable n 300 := by
  obtain ⟨p,hp,lo,hi⟩ := interval hn
  by_cases high : cutoff ≤ p
  · exact beyond_interval high lo hi
  obtain ⟨a,t,T,hroot⟩ := root hp
  obtain ⟨total,ht,build⟩ := chain hroot
  have hs := hroot.upper
  obtain ⟨r,hr,hr1,hr2⟩ := fill20 hp lo hi (by omega : total < 192*p)
  rw [← hr]
  exact build r (h p r a t T hroot (by omega) hr1 hr2)

theorem combine_band {D : Depth} (mid : Middle) (hc : Compiler D) (h : BandFormula D) :
    ∀ n, 1 ≤ n → Target.Realizable n 300 := by
  have seed : BandSeed := fun p r a t T hr hi h1 h2 =>
    of_formula hc (h p r a t T hr hi h1 h2)
  intro n _
  by_cases hn : n ≤ 300
  · exact small hn
  by_cases hl : 4*3^20 ≤ n
  · exact band_suffices seed hl
  exact mid n (by omega) (by omega)

#check recognize
#check hybrid_chain
#check beyond_interval
#check beyond
#check band_suffices
#check combine_band
#print axioms full_list
#print axioms recognize
#print axioms cutoff_large
#print axioms cutoff_exponent
#print axioms hybrid_chain
#print axioms interval
#print axioms beyond_interval
#print axioms beyond
#print axioms band_suffices
#print axioms combine_band
end ReturnFocus.D300