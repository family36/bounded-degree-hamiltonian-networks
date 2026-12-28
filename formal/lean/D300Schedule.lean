import D300Stages
import FinalClock

/- The suffix count adapts LastClock.fill to p ≥ 20. The schedules, table steps
   and controlled gates use the concrete D300 bounds. The total number
   of clock bits is chosen before any suffix, word or color. -/
namespace ReturnFocus.D300
open ClockCycle
open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open ReturnFocus.Hierarchy
open scoped Classical
variable {p k r a b w n t T : Nat}

theorem terminal {Γ : Type} {c : Nat} {A : Alphabet Γ c} {P : Word Γ w b}
    (h : w ≤ 201) (hc : Compiled A p P) (hw : Written P) :
    Target.Realizable (w+b) 300 := by
  obtain ⟨β,_,hf,hd⟩ := glue99 hc hw
  exact ⟨_,⟨hf.bijective,(fun _ => false),hf.reaches _⟩,
    fun i => Nat.le_trans (Target.essential hd i) (by omega)⟩

theorem small (hn : n ≤ 300) : Target.Realizable n 300 := by
  have hf := increment_full n
  have hd : Degree (increment n) 300 := by
    intro i
    refine ⟨List.finRange n,by rw [List.length_finRange]; omega,?_⟩
    intro x y h
    have he : x = y := funext (fun j => h j (List.mem_finRange j))
    rw [he]
  exact ⟨_,⟨hf.bijective,(fun _ => false),hf.reaches _⟩,Target.essential hd⟩

def Available (a : Nat) (u : Taps p k) := ∀ d, d ≤ a → Free d u

theorem Available.grow_lt {u : Taps p k} (h : Available a u) {d : Nat} (hd : d < a) :
    Available d (grow a u) := by
  intro j hj
  exact (h j (by omega)).kept (by omega)

theorem rom_chain (ha : 5 ≤ a) (hp : 2*a+5 ≤ p) (hr : s a+23+1 ≤ p) :
    ∃ total < 2*s a, ∀ r k b (sz : b = dim p k r) (u : Taps p k) (l : List Op),
      Available a u → Plain l → Compiled dictionary p (code (s a) sz u l) →
      Target.Realizable (total+b) 300 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a = 5
    · subst a
      refine ⟨121+s 5,by decide,?_⟩
      intro r k b sz u l hf ho hc
      have cost : tableCost 5 ≤ 2^121 := table_exp 5
      obtain ⟨next,_,he⟩ := rom_step sz u (hf _ (Nat.le_refl _)) (by decide) hp l ho hr cost
      rw [Nat.add_assoc]
      exact terminal (by decide : 121 ≤ 201)
        (.rom _ _ hc (by decide : 121 < s 5) hr he) (written _ _ _ _)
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

/-- Conjugacy of one specific physically padded word, without an
    assumption on the behavior of an already clocked network. -/
def ProductLaw (P : Word Op w b) :=
  ∃ enc dec : State b → State b,
    (∀ x, dec (enc x) = x) ∧ (∀ x, enc (dec x) = x) ∧
    ∀ β y, eval (interp P β) y = enc (increment b (dec y))

noncomputable def initial (p r a : Nat) (l : List Op) :=
  code (s a) (Route.sz p r) (SeedLower.Hooks p) l

/-- One common list, valid for every initial state and every address.
    2^54 accounts for 48 descriptor bits and 64 candidate names.
    No explicit product of a new clocked machine is assumed. -/
def Seed (p r a t : Nat) :=
  ∃ old : List Op, Plain old ∧ ProductLaw (initial p r a old) ∧
    ∃ l : List (Branch a), l.length ≤ 2^54 ∧ Covers (initial p r a old) l ∧
      Reads a (Route.sz p r) (SeedLower.Hooks p) (query a t) (fun _ => True) l

theorem first (h : Root p a t T) (seed : Seed p r a t)
    (hw : initialCost a t ≤ 2^w) (hlt : w < s a) :
    ∃ next : List Op, Plain next ∧
      Compiled dictionary p
        (code w (extend (Route.sz p r) (s a)) (grow a (SeedLower.Hooks p)) next) := by
  obtain ⟨old,ho,⟨e,d,h1,h2,he⟩,l,hl,hc,hr⟩ := seed
  have hb : Compiled dictionary p (initial p r a old) := .base _ e d h1 h2 he
  have hlen : stageCost a (l.length * (2 * (query a t + gates a))) ≤ 2^w := by
    have hm := Nat.mul_le_mul_right (2 * (query a t + gates a)) hl
    rw [← Nat.mul_assoc (2^54)] at hm
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hm _) _) hw
  have h6 := h.bounds.1
  obtain ⟨next,hn,ok⟩ := assemble_stage (Route.sz p r) (SeedLower.Hooks p)
    (free_initial a p) (by omega) h.bounds.2.1 old ho l hr hc hlen
  exact ⟨next,hn,.formula _ _ hb hlt (fun β => ok β trivial)⟩

theorem chain (h : Root p a t T) :
    ∃ total < 2*s a, ∀ r, Seed p r a t →
      Target.Realizable (total+(2*3^p+64+r)) 300 := by
  by_cases hp : p < 510
  · obtain ⟨hlen,hlt⟩ := short_room h hp
    refine ⟨201+s a, by omega, ?_⟩
    intro r seed
    obtain ⟨next,_,hc⟩ := first h seed hlen hlt
    rw [← Reduction.width_eq p r,Nat.add_assoc]
    exact terminal (Nat.le_refl _) hc (written _ _ _ _)
  obtain ⟨d,hd,hlt,hs,hr,hlen⟩ := long_room h (by omega)
  have hp' := h.bounds.2.1
  have pos := positive d
  obtain ⟨total,ht,tail⟩ := rom_chain hd (by omega : 2*d+5 ≤ p) hr
  refine ⟨total+s a,by omega,?_⟩
  intro r seed
  obtain ⟨next,hn,hc⟩ := first h seed hlen (by omega)
  have hf : Available a (SeedLower.Hooks p) := fun j _ => free_initial j p
  rw [← Reduction.width_eq p r,Nat.add_assoc]
  exact tail _ _ _ (extend (Route.sz p r) (s a)) (grow a (SeedLower.Hooks p))
    next (hf.grow_lt hlt) hn hc

def SeedLaw :=
  ∀ p r a t T, Root p a t T → r < 10*3^p → 10*3^p < 16*(2*3^p/3-64) → Seed p r a t

theorem fill20 {total : Nat} (hp : 20 ≤ p)
    (lo : 4 * 3^p ≤ n) (hi : n < 12 * 3^p) (ht : total < 192*p) :
    ∃ r, total+(2*3^p+64+r) = n ∧ r < 10*3^p ∧ 10*3^p < 16*(2*3^p/3-64) := by
  have h : 192*p ≤ 3^p := by
    have u : 192 ≤ p^2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hp 2)
    have v := Nat.mul_le_mul_right p u
    rw [← Nat.pow_succ] at v
    exact Nat.le_trans v (cube (by omega))
  exact ⟨n-(total+(2*3^p+64)),by omega,by omega,by omega⟩

theorem large (seed : SeedLaw) (hn : 4*3^20 ≤ n) : Target.Realizable n 300 := by
  obtain ⟨p,lo,hi⟩ := sandwich (B:=4) (N:=n) (by decide) (by omega)
  have hp : 20 ≤ p := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show p+1 ≤ 20 by omega)
    omega
  rw [Nat.pow_succ] at hi
  obtain ⟨a,t,T,h⟩ := root hp
  obtain ⟨total,ht,build⟩ := chain h
  have hs := h.upper
  obtain ⟨r,hr,hr1,hr2⟩ := fill20 hp lo
    (by omega : n < 12*3^p) (by omega : total < 192*p)
  rw [← hr]
  exact build r (seed p r a t T h hr1 hr2)

def Middle := ∀ n, 300 < n → n < 4*3^20 → Target.Realizable n 300

theorem all_dimensions (mid : Middle) (seed : SeedLaw) :
    ∀ n, 1 ≤ n → Target.Realizable n 300 := by
  intro n _
  by_cases hn : n ≤ 300
  · exact small hn
  by_cases hl : 4*3^20 ≤ n
  · exact large seed hl
  exact mid n (by omega) (by omega)

#check terminal
#check small
#check rom_chain
#check first
#check chain
#check large
#check all_dimensions
#print axioms terminal
#print axioms small
#print axioms rom_chain
#print axioms first
#print axioms chain
#print axioms fill20
#print axioms large
#print axioms all_dimensions
end ReturnFocus.D300