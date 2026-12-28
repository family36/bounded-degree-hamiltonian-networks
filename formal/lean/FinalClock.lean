import ReviewConstants

/- A refinement of the clock schedule using the compiler lemmas
   from Invariant, Dispatch, Assembler and Synthesis. -/
namespace ReturnFocus.LastClock
open ClockCycle
open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open scoped Classical
variable {p k r a b K C D E : Nat} {Γ : Type} {c : Nat}

theorem ready_step5 {t : Taps p k} {name : Fin (2^(Hierarchy.s a)) → Op}
    (h : Ready K p k a t name) (ha : 0 < a) (hp : Hierarchy.s (a-5)+23+1 ≤ p)
    (next : Fin (2^(Hierarchy.s (a-5))) → Op) :
    Ready K p (Hierarchy.s a+k) (a-5) (grow a t) next := by
  refine ⟨?_,.inr hp⟩
  intro d hd
  exact (h.1 d (by omega)).kept (by omega)

theorem track_step5 (sz : b = dim p k r) (t : Taps p k)
    (name : Fin (2^(Hierarchy.s a)) → Op)
    (h : Ready K p k a t name) (ha : 0 < a) (hp : Hierarchy.s (a-5)+23+1 ≤ p)
    (tail : List Op) (ht : ∀ g ∈ tail, Ordinary g) :
    let sz' := extend sz (Hierarchy.s a)
    let t' := grow a t
    Reduction.tracked (layout K) p r (a-5)
      (make (Hierarchy.s (a-5)) (fire sz' t') .nop (.ring :: tail)) := by
  dsimp only
  exact ⟨⟨_,extend sz (Hierarchy.s a),grow a t,rfl⟩,
    (fun i => (zero_only tail ht i).1),(fun i => (zero_only tail ht i).2),
    _,extend sz (Hierarchy.s a),grow a t,rfl,ready_step5 h ha hp _⟩

/-- The last clock only has to be executable. A later clock also needs a table. -/
def NextSpec (V : Family Γ) (p r a : Nat) {t b : Nat} (P : Word Γ t b) :=
  Written P ∧ ∀ h : t = Hierarchy.s (a-5), Hierarchy.s (a-5)+23+1 ≤ p →
    V p r (a-5) (h ▸ P)

def PlanLaw5 [DecidableEq Γ] (A : Alphabet Γ c) (D : Nat) (V : Family Γ) :=
  ∀ p r a b (P : Word Γ (Hierarchy.s a) b), V p r a P →
    5 ≤ a → 2*a+5 ≤ p → ∀ t : Nat,
    ∃ (act : Act Γ (Hierarchy.s a+b)) (idle : Γ) (l : List Γ)
      (pieces : Γ → List Γ) (inc : List Γ),
      l.Nodup ∧ (∀ i, P.name i ∈ l) ∧ (∀ β, act β idle = id) ∧
      Count l pieces inc (Hierarchy.budget D a) ∧
      NextSpec V p r a (make t act idle (body l pieces inc)) ∧
      ((∀ β, Pulses P act l pieces inc β) ∨
        (Hierarchy.s a+c+1 ≤ p ∧ ∀ β, HasWord A P β → Pulses P act l pieces inc β))

def Blocks5 (K D : Nat) :=
  ∀ p r a k b (sz : b = dim p k r) (t : Taps p k) (P : Word Op (Hierarchy.s a) b),
    P.act = fire sz t → Ready K p k a t P.name →
    (∀ i, legal (P.name i)) → (∀ i, P.name i = .ring ↔ i.val = 0) →
    5 ≤ a → 2*a+5 ≤ p →
    let sz' := extend sz (Hierarchy.s a)
    let t' := grow a t
    let act := fire sz' t'
    ∃ (L : Nat) (fixup inc : List Op) (dispatch : Op → List Op),
      Bound D a L ∧ 1+fixup.length ≤ L ∧ inc.length ≤ L ∧
      (∀ g, (dispatch g).length ≤ L) ∧
      (∀ g ∈ fixup, Ordinary g) ∧ (∀ g ∈ inc, Ordinary g) ∧
      (∀ g ∈ ord, ∀ u ∈ dispatch g, Ordinary u) ∧
      (∀ β x, Assembler.run act β fixup x =
        follow a sz' t' none (Sweep.repairWord a (Wiring.width a)) x) ∧
      (∀ β i y, Assembler.run act β inc (pack (i,y)) =
        pack (tick (Nat.two_pow_pos (Hierarchy.s a)) i,y)) ∧
      ∀ β, test K P β → ∀ g ∈ ord, Selected P act dispatch β g

theorem blocks_plan5 {K D : Nat} (h : Blocks5 K D) :
    PlanLaw5 dictionary D (Reduction.tracked (layout K)) := by
  intro p r a b P hP hlarge hp w
  obtain ⟨_,hv,hzero,k,sz,t,he,hr⟩ := hP
  have ha : 0 < a := by omega
  let sz' := extend sz (Hierarchy.s a)
  let t' := grow a t
  let act := fire sz' t'
  obtain ⟨L,fixup,inc,dispatch,hL,hf,hi,hd,ofix,oinc,odis,hfix,hinc,hdis⟩ :=
    h p r a k b sz t P he hr hv hzero hlarge hp
  let piece := fun g : Op => if g = .ring then .ring :: fixup else dispatch g
  have hpiece (g) : (piece g).length ≤ L := by
    unfold piece
    split
    · rw [List.length_cons]; omega
    · exact hd g
  have hord (g) (hg : g ∈ ord) : piece g = dispatch g :=
    ite_eq_right (in_ord.mp hg).1
  have both (β) (htest : test K P β) : Pulses P act order piece inc β := by
    refine ⟨?_,hinc β⟩
    intro g hg i y
    rcases List.mem_cons.mp hg with rfl|hg
    · have hsing := selected_ring sz ha hp t (hr.1 _ (Nat.le_refl _)) β i y
      have hh : piece .ring = .ring :: fixup := ite_eq_left rfl
      rw [hh,show Assembler.run act β (.ring :: fixup) (pack (i,y)) =
        Assembler.run act β fixup (act β .ring (pack (i,y))) from rfl]
      rw [hfix]
      simp only [hzero i,he]
      exact hsing
    · rw [hord g hg]
      exact hdis β htest g hg i y
  refine ⟨act,.nop,order,piece,inc,no_repeats,(fun i => in_order (hv i)),
    (fun β => nop sz' t' β),count_all _ _ _ hL hpiece hi,?_,?_⟩
  · have htail := emit_plain piece inc
      (by intro g hg; rw [hord g hg]; exact odis g hg) oinc
    have ht : ∀ g ∈ fixup ++ (ord.flatMap piece ++ inc), Ordinary g := by
      intro g hg
      exact (List.mem_append.mp hg).elim (ofix g) (htail g)
    have hb : body order piece inc = .ring :: (fixup ++ (ord.flatMap piece ++ inc)) := by
      simp [body,order,piece,List.append_assoc]
    rw [hb]
    refine ⟨⟨machine sz' t' (fun u : Op => u),rfl⟩,?_⟩
    intro eq hregion
    subst w
    exact track_step5 sz t P.name hr ha hregion _ ht
  · rcases hr.2 with h|h
    · exact .inl fun β => both β (.inl h.2)
    · exact .inr ⟨h, fun β hm => both β (.inr hm)⟩

theorem blocks5 (hE : 44 ≤ E) (hD : 22 + E ≤ D) (hq : Query K E) (hg : Gates E) :
    Blocks5 K D := by
  intro p r a k b sz t P he hr _ _ hlarge hp
  have ha : 0 < a := by omega
  obtain ⟨d,hd,ho,hs⟩ := dispatch hq hg sz t P he hr ha hp
  obtain ⟨u,hu,huo,hue⟩ := Phase.fixup a
  refine ⟨4*Hierarchy.budget E a,u,PrefixMachine.inc (Hierarchy.s a),d,
    Dispatch.bounded hD a,?_,?_,hd,huo,PrefixMachine.inc_ordinary _,ho,
    hue (extend sz (Hierarchy.s a)) (grow a t) hp, PrefixMachine.inc_eq (Hierarchy.s a) sz (grow a t), hs⟩
  · have h : u.length ≤ Hierarchy.budget E a :=
      Nat.le_trans hu (pow_cost (c:=37) (d:=7) hE a)
    have hpos : 0 < Hierarchy.budget E a := Nat.two_pow_pos _
    omega
  · have h : (PrefixMachine.inc (Hierarchy.s a)).length ≤ Hierarchy.budget E a :=
      Nat.le_trans (PrefixMachine.inc_size _) (pow_cost (c:=7) (d:=4) (by omega) a)
    omega

def StepLaw5 (A : Alphabet Γ c) (D : Nat) (V : Family Γ) :=
  ∀ p r a b (P : Word Γ (Hierarchy.s a) b), V p r a P →
    5 ≤ a → 2*a+5 ≤ p → ∀ t : Nat,
    Hierarchy.budget D a ≤ 2^t →
    ∃ Q : Word Γ t (Hierarchy.s a + b),
      NextSpec V p r a Q ∧
      ((∀ β, Implements (interp P β) (interp Q β)) ∨
      (Hierarchy.s a+c+1 ≤ p ∧ ∀ β, HasWord A P β → Implements (interp P β) (interp Q β)))

theorem plan_step5 [DecidableEq Γ] {A : Alphabet Γ c} {V : Family Γ}
    (hp : PlanLaw5 A D V) : StepLaw5 A D V := by
  intro p r a b P hv ha hper hroom hlen
  obtain ⟨act,idle,l,pieces,inc,hl,hc,hi,hk,v,h⟩ := hp p r a b P hv ha hper hroom
  have hx := Nat.le_trans (size_body l pieces inc _ hk) hlen
  refine ⟨_,v,?_⟩
  rcases h with h|⟨hfit,h⟩
  · exact .inl (fun β => assemble P act idle l pieces inc hl hc hx β (hi β) (h β))
  · exact .inr ⟨hfit, fun β he =>
      assemble P act idle l pieces inc hl hc hx β (hi β) (h β he)⟩

theorem step (K : Nat) : StepLaw5 dictionary (Synthesis.charge K) (Reduction.tracked (layout K)) := by
  have he : 44 ≤ Synthesis.exponent K := Nat.le_add_right _ _
  exact plan_step5 (blocks_plan5 (blocks5 he (Nat.le_refl _)
    (Synthesis.query he (Nat.le_add_left _ _)) (Synthesis.gates he)))

/- For small p, use the unindexed seed with exponent 6. -/
theorem initial6 {C : Nat} (hC : 17 ≤ C) (hp : 33 ≤ p)
    (hs : C*p ≤ Hierarchy.s a)
    (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :
    ∃ (l : List Op) (enc dec : State (Reduction.W p r) → State (Reduction.W p r)),
      l.length ≤ 2^(Hierarchy.s a) ∧
      (∀ i : Fin (2^(Hierarchy.s a)),
        legal (l[i.val]?.getD .nop) ∧ (l[i.val]?.getD .nop = .ring ↔ i.val = 0)) ∧
      (∀ x, dec (enc x) = x) ∧ (∀ x, enc (dec x) = x) ∧
      ∀ β y, eval (interp (make (Hierarchy.s a) (SeedLower.hardware p r) .nop l) β) y =
        enc (increment _ (dec y)) := by
  obtain ⟨w,hw⟩ := Reduction.has_carry p r
  obtain ⟨u,hu⟩ := ShearRoute.shears6 hr hc hp
  obtain ⟨v,hv⟩ := SeedLower.terms_exist hr (by omega) (by decide : 3 ≤ 6)
  have hp' : 14 ≤ p := by omega
  have h2 := SeedLower.size_seed hu hv hw hp' hC hs
  let e := Carry.baseAssign p r hr hc
  have h1 : (Carry.schedule e w).length ≤ 2^(Hierarchy.s a) := by
    rw [Carry.schedule_length]
    have hx := Carry.carry_budget_bound p r hr hc
    have hl := Nat.mul_le_mul_right p hC
    have hg := hw.1
    exact Nat.le_trans (by omega : w.length+3 ≤ 2^(14+6*p))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hm (x) : eval (Carry.indexed (Hierarchy.s a) (Carry.schedule e w)) x =
      Carry.enc e (increment _ (Carry.dec e x)) := by
    rw [Carry.eval_indexed _ _ h1,Carry.schedule,Carry.runOps,Carry.runOps,
      Carry.runOps_append,Carry.runOps_leaf,hw.2]
    obtain ⟨q,hq⟩ := Ring.odd_power p
    exact Carry.rotated e ⟨q,by omega⟩ x
  obtain ⟨enc,dec,h1',h2',he⟩ := assemble_seed e w (SeedLower.hardware p r) .nop
    (SeedLower.emit u v) (Route.π p r) (Route.ρ p r) (Route.ρπ p r) (Route.πρ p r)
    h1 h2 (nop _ _) hm (fun β g _ => SeedLower.macro_eval hu hv β g)
  refine ⟨_,enc,dec,h2,?_,h1',h2',he⟩
  obtain ⟨tail,hx,ht⟩ := SeedLower.tail_plain hu hv w
  rw [hx]
  exact zero_only _ ht

#print axioms step
#print axioms initial6
open Hierarchy
abbrev H := HamiltonianAudit.K
def finalWidth := HamiltonianAudit.D * 219^2
abbrev BoundD := finalWidth + 99
set_option maxHeartbeats 4000000 in
theorem numeric : s 104 ≤ finalWidth ∧ finalWidth < s 105 ∧
    BoundD < 10^50 ∧ 230 * BoundD < s 109 + 99 := by
  unfold BoundD finalWidth
  rw [HamiltonianAudit.cost.2]
  decide +kernel

theorem terminal {w : Nat} {P : Word Op w b} (ha : w ≤ finalWidth)
    (hc : Compiled dictionary p P) (hw : Written P) : Outcome (w + b) BoundD := by
  obtain ⟨β,_,hf,hd⟩ := glue99 hc hw
  refine ⟨_,hf,?_⟩
  intro i
  obtain ⟨w,hw,he⟩ := hd i
  exact ⟨w,Nat.le_trans hw (Nat.add_le_add_right ha 99),he⟩

/-- Choose the sum of all clock widths before choosing r and the program. -/
theorem chain5 (a p : Nat) (_hp : 33 ≤ p) (hs : s a < 96*p) :
    ∃ total ≤ 2*s a, ∀ r b (P : Word Op (s a) b),
      Reduction.tracked (layout H) p r a P → Compiled dictionary p P →
      Outcome (total + b) BoundD := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases tiny : a < 105
    · refine ⟨s a, by omega, ?_⟩
      intro r b P hP hc
      obtain ⟨⟨_,sz,t,he⟩,_⟩ := hP
      have h : s a ≤ s 104 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact terminal (Nat.le_trans h numeric.1) hc ⟨machine sz t (fun u : Op => u),he⟩
    have hpos : 0 < s a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have scale : 48*(2*a+5) ≤ 3^a := by
      suffices ∀ i : Nat, 105 ≤ i → 48*(2*i+5) ≤ 3^i from this a (by omega)
      intro i
      induction i with
      | zero => omega
      | succ i hi =>
        intro h'
        by_cases he : i+1 = 105
        · rw [he]; decide
        specialize hi (by omega)
        rw [Nat.pow_succ]
        omega
    have period : 2*a+5 ≤ p := by unfold s at hs; omega
    by_cases last : a < 110
    · have small : finalWidth < s a := Nat.lt_of_lt_of_le numeric.2.1
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      refine ⟨finalWidth+s a, by omega, ?_⟩
      intro r b P hv hc
      have room : budget (Synthesis.charge H) a ≤ 2^finalWidth :=
        Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*a+1 ≤ 219) 2))
      obtain ⟨Q,hq,he⟩ := step H p r a b P hv (by omega) period finalWidth room
      have cq : Compiled dictionary p Q := by
        rcases he with h'|⟨fit,h'⟩
        · exact .formula _ _ hc small h'
        · exact .rom _ _ hc small fit h'
      rw [Nat.add_assoc]
      exact terminal (Nat.le_refl _) cq hq.1
    have h110 : 110 ≤ a := by omega
    have ratio : s a = 243*s (a-5) := by
      unfold s
      conv => lhs; rw [show a = a-5+5 by omega,Nat.pow_add]
      omega
    have storage : s (a-5)+23+1 ≤ p := by omega
    have room : budget (Synthesis.charge H) a ≤ 2^(s (a-5)) :=
      Nat.pow_le_pow_right (by decide) (HamiltonianAudit.room a h110)
    obtain ⟨t,ht,ih'⟩ := ih (a-5) (by omega) (by omega)
    refine ⟨t+s a, by omega, ?_⟩
    intro r b P hv hc
    obtain ⟨Q,hq,he⟩ := step H p r a b P hv (by omega) period (s (a-5)) room
    have hlt : s (a-5) < s a := by omega
    have cq : Compiled dictionary p Q := by
      rcases he with h'|⟨fit,h'⟩
      · exact .formula _ _ hc hlt h'
      · exact .rom _ _ hc hlt fit h'
    rw [Nat.add_assoc]
    exact ih' r _ Q (hq.2 rfl storage) cq

/-- Large seeds can reuse the existing base law with the auxiliary parameter D = 0.
    Only the base law uses this parameter. All subsequent compilation uses the full charge. -/
theorem large_seed (hp : lower 32 0 23 ≤ p) (hs : 32*p ≤ s a) (ha : 105 ≤ a)
    (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :
    ∃ P : Word Op (s a) (2*3^p+64+r),
      Reduction.tracked (layout H) p r a P ∧ Compiled dictionary p P := by
  have h : BaseLaw 32 0 23 (Reduction.tracked (layout H)) :=
    Reduction.seed_law (by decide) (SeedLower.pieces (by decide)
      (Pitch.seed AllDimensions.read_seed 0))
  obtain ⟨P,hv,e,d,h1,h2,he⟩ := h p r a hp hs (by unfold threshold; omega) hr hc
  exact ⟨P,hv,.base P e d h1 h2 he⟩

theorem single_seed (hp : 33 ≤ p) (hs : 32*p ≤ s a) (ha : a < 105)
    (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) :
    Outcome (s a + (2*3^p+64+r)) BoundD := by
  obtain ⟨l,e,d,_,_,h1,h2,he⟩ := initial6 (by decide : 17 ≤ 32) hp hs hr hc
  rw [← Reduction.width_eq p r]
  let P := make (s a) (SeedLower.hardware p r) .nop l
  have h : s a ≤ s 104 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact terminal (p:=p) (P:=P) (Nat.le_trans h numeric.1) (.base P e d h1 h2 he)
    ⟨machine (Route.sz p r) (SeedLower.Hooks p) (fun u : Op => u),rfl⟩

theorem fill {n p t : Nat} (hp : 33 ≤ p)
    (lo : 4 * 3^p ≤ n) (hi : n < 12 * 3^p) (ht : t < 192*p) :
    ∃ r, t+(2*3^p+64+r) = n ∧ r < 10*3^p ∧ 10*3^p < 16*(2*3^p/3-64) := by
  have h : 192*p ≤ 3^p := by
    have u : 192 ≤ p^2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hp 2)
    have v := Nat.mul_le_mul_right p u
    rw [← Nat.pow_succ] at v
    exact Nat.le_trans v (cube (by omega))
  exact ⟨n-(t+(2*3^p+64)),by omega,by omega,by omega⟩

/-- Covers all dimensions including zero. -/
theorem explicit_outcome (n : Nat) : Outcome n BoundD := by
  by_cases hn : 4 * 3^33 ≤ n
  · obtain ⟨p,lo,hi⟩ := sandwich (B:=4) (N:=n) (by decide) (by omega)
    have hp : 33 ≤ p := by
      apply Classical.byContradiction
      intro h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show p+1 ≤ 33 by omega)
      omega
    rw [Nat.pow_succ] at hi
    have hi' : n < 12*3^p := by omega
    obtain ⟨b,hl,hu⟩ := sandwich (B:=2) (N:=32*p-1) (by decide) (by omega)
    let a := b+1
    have hs : 32*p ≤ s a := by unfold s a; omega
    have hs' : s a < 96*p := by unfold s a; rw [Nat.pow_succ]; omega
    by_cases small : a < 105
    · obtain ⟨r,hr,h1,h2⟩ := fill hp lo hi' (by omega : s a < 192*p)
      rw [← hr]
      exact single_seed hp hs small h1 h2
    have ha : 105 ≤ a := by omega
    have big : lower 32 0 23 ≤ p := by
      have bound : s 105 ≤ s a :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)
      have : 96*(lower 32 0 23) ≤ s 105 := by decide
      omega
    obtain ⟨t,ht,hbuild⟩ := chain5 a p hp hs'
    obtain ⟨r,hr,h1,h2⟩ := fill hp lo hi' (by omega : t < 192*p)
    obtain ⟨P,hP,hc⟩ := large_seed big hs ha h1 h2
    rw [← hr]
    exact hbuild r _ P hP hc
  · have bound : 4 * 3^33 ≤ BoundD := by have := numeric.1; unfold BoundD; exact Nat.le_trans (by decide : 4 * 3^33 ≤ s 104) (by omega)
    refine ⟨increment n, increment_full n, ?_⟩
    intro i
    refine ⟨List.finRange n, by rw [List.length_finRange]; omega, ?_⟩
    intro x y he
    have hx : x = y := funext (fun j => he j (List.mem_finRange j))
    rw [hx]

theorem explicit_cycle (n : Nat) :
    ∃ f : State n → State n, Full f (2^n) ∧
      ∀ i, Target.inDeg f i ≤ finalWidth + 99 := by
  obtain ⟨f,hf,hd⟩ := explicit_outcome n
  exact ⟨f,hf,Target.essential hd⟩

theorem improved (n : Nat) : ∃ f : State n → State n, Target.Hamiltonian f ∧
    ∀ i, Target.inDeg f i < 10^50 := by
  obtain ⟨f,hf,hd⟩ := explicit_cycle n
  exact ⟨f, ⟨hf.bijective,(fun _ => false),hf.reaches _⟩,
    fun i => Nat.lt_of_le_of_lt (hd i) numeric.2.2.1⟩

#print axioms numeric
#print axioms chain5
#print axioms large_seed
#print axioms single_seed
#print axioms explicit_outcome
#check explicit_cycle
#print axioms explicit_cycle
#check improved
#print axioms improved
end ReturnFocus.LastClock
