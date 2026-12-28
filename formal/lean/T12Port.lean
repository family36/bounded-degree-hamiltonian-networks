import U11Core
import PortGate

/- The conditional letter writes three physical ports at once.
   The input read by every such letter is the same fixed root or a constant. -/
namespace ReturnFocus.T12Reader
open ClockCycle Locality PhysicalRing OpCodes Assembler Bridge Dispatch
open Formula (Triple)
variable {p k r b s : Nat}

def regs (sz : b = dim p k r) (x : State b) : Triple :=
  (x (CellBit sz 0),x (CellBit sz 1),x (CellBit sz 2))

def write (sz : b = dim p k r) (x : State b) (v : Triple) : State b := fun j =>
  if j = CellBit sz 0 then v.1 else
  if j = CellBit sz 1 then v.2.1 else
  if j = CellBit sz 2 then v.2.2 else x j

def among (sz : b = dim p k r) (j : Fin b) : Prop :=
  j = CellBit sz 0 ∨ j = CellBit sz 1 ∨ j = CellBit sz 2

theorem regs_write (sz : b = dim p k r) (x : State b) (v : Triple) :
    regs sz (write sz x v) = v := by
  have h10 := PortControl.bit_ne sz (show (1 : Port) ≠ 0 by decide)
  have h20 := PortControl.bit_ne sz (show (2 : Port) ≠ 0 by decide)
  have h21 := PortControl.bit_ne sz (show (2 : Port) ≠ 1 by decide)
  simp only [regs,write,h10,h20,h21,ite_true,ite_false]

theorem write_regs (sz : b = dim p k r) (x : State b) :
    write sz x (regs sz x) = x := by
  funext j
  simp only [write,regs]
  split
  · next h => rw [h]
  split
  · next h => rw [h]
  split
  · next h => rw [h]
  · rfl

theorem write_write (sz : b = dim p k r) (x : State b) (u v : Triple) :
    write sz (write sz x u) v = write sz x v := by
  funext j
  unfold write
  split <;> simp_all

theorem write_out (sz : b = dim p k r) (x : State b) (u : Triple) (j : Fin b)
    (hj : ¬ among sz j) : write sz x u j = x j := by
  have h0 : j ≠ CellBit sz 0 := fun h => hj (Or.inl h)
  have h1 : j ≠ CellBit sz 1 := fun h => hj (Or.inr (Or.inl h))
  have h2 : j ≠ CellBit sz 2 := fun h => hj (Or.inr (Or.inr h))
  simp only [write,h0,h1,h2,ite_false]

theorem write_flip (sz : b = dim p k r) (x : State b) :
    write sz x (!(regs sz x).1,(regs sz x).2) = toggle (CellBit sz 0) x := by
  funext j
  by_cases h : j = CellBit sz 0
  · subst j
    rw [toggle_at]
    simp only [write,regs,ite_true]
  · rw [toggle,ite_eq_right h]
    exact (show write sz x (!(regs sz x).1,(regs sz x).2) j = write sz x (regs sz x) j by
      simp only [write,h,ite_false]).trans (congrFun (write_regs sz x) j)

/-- The update reads the three ports and, if c is false, the fixed root d.
    It preserves the value of every other coordinate. -/
def condPort (sz : b = dim p k r) (d : Fin b) (c : Bool)
    (v : Guard.Frame Triple) (x : State b) : State b :=
  write sz x (if (if c then true else x d) then Guard.act v (regs sz x) else regs sz x)

theorem cond_support (sz : b = dim p k r) (d j : Fin b) (hj : among sz j) :
    ∃ l : List (Fin b), l.length ≤ 3 ∧ ∀ (c : Bool) (v : Guard.Frame Triple),
      Wiring.Depends (fun x => condPort sz d c v x j) (j :: l) := by
  have hl : ∃ l : List (Fin b), l.length ≤ 3 ∧
      CellBit sz 0 ∈ j :: l ∧ CellBit sz 1 ∈ j :: l ∧ CellBit sz 2 ∈ j :: l ∧ d ∈ j :: l := by
    rcases hj with h|h|h
    · exact ⟨[CellBit sz 1,CellBit sz 2,d],by simp [h]⟩
    · exact ⟨[CellBit sz 0,CellBit sz 2,d],by simp [h]⟩
    · exact ⟨[CellBit sz 0,CellBit sz 1,d],by simp [h]⟩
  obtain ⟨l,n,h0,h1,h2,hd⟩ := hl
  refine ⟨l,n,?_⟩
  intro c v x y h
  have hr : regs sz x = regs sz y := by rw [regs,regs,h _ h0,h _ h1,h _ h2]
  simp only [condPort,write,h d hd,hr,h j List.mem_cons_self]

/-- Reading the prefixed clock ignores all changes of the three ports. -/
def clockPart (s : Nat) (x : State (s+b)) : Formula.Bits s := fun j => x (j.castAdd b)

theorem clockPart_write (sz : b = dim p k r) (x : State (s+b)) (v : Triple) :
    clockPart s (write (extend sz s) x v) = clockPart s x := by
  funext j
  apply write_out
  have ne (z : Port) : j.castAdd b ≠ CellBit (extend sz s) z := by
    rw [← clock_wire sz j]
    exact (inject_wire _).ne (by intro e; cases e)
  exact fun h => h.elim (ne 0) (fun h' => h'.elim (ne 1) (ne 2))

theorem clockPart_pack (i : Fin (2^s)) (y : State b) :
    clockPart s (pack (i,y)) = binary i := by
  funext j
  simp only [clockPart,pack,Fin.addCases_left]

theorem exchange_toggle (u v : Fin b) (hu : u ≠ v) (x : State b) :
    PortGate.exchange u v (toggle v (PortGate.exchange u v x)) = toggle u x := by
  funext j
  by_cases h : j = u
  · subst j
    simp [PortGate.exchange,toggle,hu.symm]
  by_cases h' : j = v
  · subst j
    simp [PortGate.exchange,toggle,hu.symm,hu]
  simp only [PortGate.exchange,toggle,h,h',ite_false]

#check regs
#print axioms regs
#check write
#print axioms write
#check among
#print axioms among
#check regs_write
#print axioms regs_write
#check write_regs
#print axioms write_regs
#check write_write
#print axioms write_write
#check write_out
#print axioms write_out
#check write_flip
#print axioms write_flip
#check condPort
#print axioms condPort
#check cond_support
#print axioms cond_support
#check clockPart
#print axioms clockPart
#check clockPart_write
#print axioms clockPart_write
#check clockPart_pack
#print axioms clockPart_pack
#check exchange_toggle
#print axioms exchange_toggle
end ReturnFocus.T12Reader
