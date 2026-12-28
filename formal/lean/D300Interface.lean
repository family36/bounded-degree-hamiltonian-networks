import D300Schedule

namespace ReturnFocus.D300
open ClockCycle
open ReturnFocus Locality PhysicalRing OpCodes Invariant Assembler Bridge Dispatch
open ReturnFocus.Hierarchy
open scoped Classical
variable {p r a b w n t : Nat}

abbrev Depth := {n : Nat} → Formula.Expr n → Nat

def Compiler (D : Depth) :=
  ∀ (a H : Nat) (e : Formula.Expr (s a)), D e ≤ H → ∀ z : Port,
    ∃ w : List Op, w.length ≤ 336 * (4 * s a + 1) * 4^H ∧
      (∀ u ∈ w, Ordinary u) ∧
      ∀ {p k r b : Nat} (sz : b = dim p k r) (t : Taps p k)
        (β : Dye) (i : Fin (2^(s a))) (y : State b),
        Assembler.run (StepAct a sz t) β w (pack (i,y)) =
          pack (i,if Formula.val (binary i) e then toggle (CellBit sz z) y else y)

def FormulaCover (D : Depth) (t : Nat) (P : Word Op (s a) b) :=
  ∃ l : List (Branch a), l.length ≤ 2^54 ∧ Covers P l ∧
    ∀ u ∈ l, Ordinary u.op ∧ ∃ e : Formula.Expr (s a), D e ≤ 19+4*t ∧
      ∀ i, u.onBit i = Formula.val (binary i) e

def FormulaSeed (D : Depth) (p r a t : Nat) :=
  ∃ old : List Op, Plain old ∧ ProductLaw (initial p r a old) ∧
    FormulaCover D t (initial p r a old)

theorem of_formula {D : Depth} (hc : Compiler D) (h : FormulaSeed D p r a t) :
    Seed p r a t := by
  obtain ⟨old,ho,he,l,hl,cv,h⟩ := h
  refine ⟨old,ho,he,l,hl,cv,?_⟩
  intro u hu
  obtain ⟨hg,e,hd,eq⟩ := h u hu
  refine ⟨hg,?_⟩
  intro z
  obtain ⟨w,hw,ow,ew⟩ := hc a _ e hd z
  refine ⟨w,hw,ow,?_⟩
  intro β _ i y
  rw [eq]
  exact ew (Route.sz p r) (SeedLower.Hooks p) β i y

def FormulaLaw (D : Depth) :=
  ∀ p r a t T, Root p a t T → r < 10*3^p → 10*3^p < 16*(2*3^p/3-64) →
    FormulaSeed D p r a t

theorem of_compiler {D : Depth} (hc : Compiler D) (h : FormulaLaw D) : SeedLaw :=
  fun p r a t T hr h1 h2 => of_formula hc (h p r a t T hr h1 h2)

/-- Fixed data supports must work simultaneously at all phases. -/
def Common (P : Program w b) (d : Nat) :=
  ∀ i : Fin b, ∃ l : List (Fin b), l.length ≤ d ∧
    ∀ j, Wiring.Depends (fun x => P j x i) l

theorem single_clock {d : Nat} {P : Program w b} (hp : Good P) (hr : Common P d)
    (hd : w+d ≤ 300) : Target.Realizable (w+b) 300 := by
  have hf := net_full P hp
  have deg : Degree (net P) 300 := by
    let clock := (List.finRange w).map (Fin.castAdd b)
    have len : clock.length = w := by simp [clock]
    have clockEq (x y : State (w+b)) (h : ∀ i ∈ clock, x i = y i) :
        (unpack (s:=w) (b:=b) x).1 = (unpack (s:=w) (b:=b) y).1 := by
      apply congrArg num
      funext z
      exact h _ (List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩)
    intro j
    cases j using Fin.addCases with
    | left j =>
      refine ⟨clock,by omega,?_⟩
      intro x y hxy
      simp only [net,pack,step,Fin.addCases_left,clockEq x y hxy]
    | right j =>
      obtain ⟨l,hl,hj⟩ := hr j
      refine ⟨clock ++ l.map (Fin.natAdd w),?_,?_⟩
      · rw [List.length_append,len,List.length_map]; omega
      intro x y hxy
      have hc := clockEq x y (fun i hi => hxy _ (List.mem_append.mpr (.inl hi)))
      simp only [net,pack,step,Fin.addCases_right,hc]
      apply hj
      intro i hi
      exact hxy _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  exact ⟨_,⟨hf.bijective,(fun _ => false),hf.reaches _⟩,Target.essential deg⟩

def SingleLaw :=
  ∀ n, 300 < n → n < 4*3^20 → ∃ w b d, w+b = n ∧ w+d ≤ 300 ∧
    ∃ P : Program w b, Good P ∧ Common P d

theorem of_single (h : SingleLaw) : Middle := by
  intro n h1 h2
  obtain ⟨w,b,d,e,hd,P,hp,hr⟩ := h n h1 h2
  rw [← e]
  exact single_clock hp hr hd

theorem combine {D : Depth} (hc : Compiler D) (h : FormulaLaw D) (hs : SingleLaw) :
    ∀ n, 1 ≤ n → Target.Realizable n 300 :=
  all_dimensions (of_single hs) (of_compiler hc h)

#check of_formula
#check single_clock
#check combine
#print axioms of_formula
#print axioms of_compiler
#print axioms single_clock
#print axioms of_single
#print axioms combine
end ReturnFocus.D300