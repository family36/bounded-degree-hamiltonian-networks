import PortControl

/-!
One controlled port edge in six ordinary instructions.
A dirty port v temporarily holds the original control h. The two edge
calls apply to the SAME reserved row and cancel the unknown previous
value of v. No cell translation or initialized auxiliary bit is needed.
-/
namespace ReturnFocus.PortGate
open ClockCycle
open Locality PhysicalRing Bridge OpCodes Dispatch PortControl Invariant

variable {a b p k r s E : Nat}

/-! Elementary exchange and toggle identities on the actual cube. -/

def exchange (h v : Fin b) (x : State b) : State b :=
  fun i => if i = h then x v else if i = v then x h else x i

theorem exchange_twice (h v : Fin b) (x : State b) : exchange h v (exchange h v x) = x := by
  funext i
  by_cases he : h = v
  · subst v
    by_cases hi : i = h <;> simp [exchange,hi]
  by_cases hi : i = h
  · subst i; simp [exchange,Ne.symm he]
  by_cases hi' : i = v
  · subst i; simp [exchange,Ne.symm he]
  simp only [exchange,hi,hi',ite_false]

theorem commute_toggle (h v t : Fin b) (hh : h ≠ t) (hv : v ≠ t) (x : State b) :
    exchange h v (toggle t x) = toggle t (exchange h v x) := by
  funext i
  by_cases hi : i = t
  · subst i
    simp only [exchange,toggle,Ne.symm hh,Ne.symm hv,ite_false,ite_true]
  simp only [exchange,toggle,hi,hh,hv,ite_false]

theorem spare_toggle {j t : Fin b} (h : j ≠ t) : Spare j (toggle t) := by
  refine ⟨toggle2 t,fun _ => ite_eq_right h,?_⟩
  intro x
  funext i
  by_cases hi : i = j
  · subst i; simp [toggle,h]
  by_cases ht : i = t
  · subst i; simp [toggle,Ne.symm h]
  simp only [toggle,hi,ht,ite_false]

theorem restore (j h v t : Fin b)
    (jh : j ≠ h) (jv : j ≠ v) (hv : h ≠ v) (ht : h ≠ t) (vt : v ≠ t)
    (x : State b) :
    exchange h v (controlled j (controlled v (toggle t)) (exchange h v x)) =
      controlled j (controlled h (toggle t)) x := by
  have hj : exchange h v x j = x j := by simp only [exchange,jh,jv,ite_false]
  have hh : exchange h v x v = x h := by simp only [exchange,Ne.symm hv,ite_true,ite_false]
  unfold controlled
  rw [hj,hh]
  cases x j <;> cases x h <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,commute_toggle h v t ht vt,exchange_twice]

theorem six (j h v t : Fin b)
    (jh : j ≠ h) (jv : j ≠ v) (hv : h ≠ v) (jt : j ≠ t) (ht : h ≠ t) (vt : v ≠ t)
    (x : State b) :
    exchange h v (controlled h (toggle t) (conjunction j v h
      (controlled h (toggle t) (conjunction j v h (exchange h v x))))) =
      controlled j (controlled h (toggle t)) x := by
  rw [both j v h (toggle t) (spare_toggle jt) (spare_toggle vt)
    (spare_toggle ht) jh hv.symm,restore j h v t jh jv hv ht vt]

/-! The real portEdge is controlled by exactly the named port. -/

def target (sz : b = dim p k r) (h : Port) :=
  wire sz (.cell (residue p (reserved h)) false)

theorem reserved_lt (h : Port) : reserved h < 96 := by
  unfold reserved eligible
  omega

theorem target_ne (sz : b = dim p k r) (j h : Port) : CellBit sz j ≠ target sz h := by
  exact (inject_wire sz).ne (by intro e; cases e)

theorem edge_fire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (hp : 96 ≤ 3^p) (h : Port) :
    fire sz t β (.portEdge h) = controlled (CellBit sz h) (toggle (target sz h)) := by
  have hr : (residue p (reserved h)).val = reserved h :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (reserved_lt h) hp)
  funext x
  apply ext_wire sz
  intro i
  rw [PrefixMachine.one]
  by_cases hi : i = .cell (residue p (reserved h)) false
  · subst i
    simp only [physicalRow,hr,ite_true,Row.run,source,terminal,Option.getD_some]
    change (x (target sz h) ^^ x (CellBit sz h)) =
      controlled (CellBit sz h) (toggle (target sz h)) x (target sz h)
    cases hx : x (CellBit sz h) <;> simp [controlled,hx,toggle_at]
  · have ne : wire sz i ≠ target sz h := (inject_wire sz).ne hi
    have idleRow : physicalRow t β i (.portEdge h) = idle := by
      cases i with
      | y => rfl
      | tape => rfl
      | cell c low =>
        cases low with
        | true => rfl
        | false =>
          have he : c.val ≠ reserved h := fun e => hi
            (congrArg (fun u => Site.cell u false) (Fin.ext (e.trans hr.symm)))
          simp only [physicalRow,he,ite_false]
    rw [idleRow]
    change x (wire sz i) = _
    unfold controlled
    split
    · exact (ite_eq_right ne).symm
    · rfl

theorem edge_spare (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (hp : 96 ≤ 3^p) {j h : Port} (hj : j ≠ h) :
    Spare (CellBit sz j) (fire sz t β (.portEdge h)) := by
  rw [edge_fire sz t β hp h]
  exact spare_cond (bit_ne sz hj) (spare_toggle (target_ne sz _ _))
    (spare_toggle (target_ne sz _ _))

theorem swap_fire (sz : b = dim p k r) (t : Taps p k) (β : Dye)
    (h v : Port) (hne : h ≠ v) (x : State b) :
    fire sz t β (.swap (.y h) (.y v)) x = exchange (CellBit sz h) (CellBit sz v) x := by
  apply ext_wire sz
  intro i
  rw [PrefixMachine.one]
  by_cases hi : i = .y h
  · subst i
    simp [physicalRow,terminal,gate,source,Row.run,exchange,CellBit]
  have ne : wire sz i ≠ CellBit sz h := (inject_wire sz).ne hi
  by_cases hv : i = .y v
  · subst i
    simp [physicalRow,terminal,gate,source,Row.run,exchange,CellBit,hne,ne]
  have ne' : wire sz i ≠ CellBit sz v := (inject_wire sz).ne hv
  simp [physicalRow,terminal,gate,Ne.symm hi,Ne.symm hv,source,Row.run,exchange,ne,ne',idle]

/-! Prefix compatibility. The new tap table is arbitrary. -/

theorem pack_target (sz : b = dim p k r) (h : Port) (i : Fin (2^s)) (x : State b) :
    toggle (target (extend sz s) h) (pack (i,x)) =
      pack (i,toggle (target sz h) x) := by
  have e : target (extend sz s) h = (target sz h).natAdd s :=
    old_wire sz s (.cell (residue p (reserved h)) false)
  rw [e]
  funext j
  cases j using Fin.addCases with
  | left j =>
    have ne : j.castAdd b ≠ (target sz h).natAdd s := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    simp only [toggle,ne,ite_false,pack,Fin.addCases_left]
  | right j =>
    simp [toggle,pack,Fin.ext_iff]

theorem pack_exchange (sz : b = dim p k r) (h v : Port) (i : Fin (2^s)) (x : State b) :
    exchange (CellBit (extend sz s) h) (CellBit (extend sz s) v) (pack (i,x)) =
      pack (i,exchange (CellBit sz h) (CellBit sz v) x) := by
  have e (u : Port) : CellBit (extend sz s) u = (CellBit sz u).natAdd s := old_wire sz s (.y u)
  rw [e,e]
  funext j
  cases j using Fin.addCases with
  | left j =>
    have ne (u : Port) : j.castAdd b ≠ (CellBit sz u).natAdd s := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    simp only [exchange,ne,ite_false,pack,Fin.addCases_left]
  | right j =>
    simp [exchange,pack,Fin.ext_iff]

theorem pack_edge (sz : b = dim p k r) (t' : Taps p (s+k)) (β : Dye)
    (hp : 96 ≤ 3^p) (h : Port) (i : Fin (2^s)) (x : State b) :
    Assembler.run (fire (extend sz s) t') β [.portEdge h] (pack (i,x)) =
      pack (i,controlled (CellBit sz h) (toggle (target sz h)) x) := by
  change fire (extend sz s) t' β (.portEdge h) (pack (i,x)) = _
  rw [edge_fire _ _ _ hp,controlled,controlled,pack_bit sz]
  split
  · exact pack_target sz h i x
  · rfl

def swapOp (h v : Port) := Op.swap (.y h) (.y v)

theorem pack_swap (sz : b = dim p k r) (t' : Taps p (s+k)) (β : Dye)
    (h v : Port) (hne : h ≠ v) (i : Fin (2^s)) (x : State b) :
    Assembler.run (fire (extend sz s) t') β [swapOp h v] (pack (i,x)) =
      pack (i,exchange (CellBit sz h) (CellBit sz v) x) := by
  change fire (extend sz s) t' β (.swap (.y h) (.y v)) (pack (i,x)) = _
  rw [swap_fire _ _ _ _ _ hne,pack_exchange sz]

def word (j h v : Port) : List Op :=
  [swapOp h v] ++ ([andOp j v h] ++ ([.portEdge h] ++
    ([andOp j v h] ++ ([.portEdge h] ++ [swapOp h v]))))

theorem word_length (j h v : Port) : (word j h v).length = 6 := rfl

theorem word_ordinary {j h v : Port} (jh : j ≠ h) (jv : j ≠ v) (hv : h ≠ v) :
    ∀ g ∈ word j h v, Ordinary g := by
  have a := andOrd jv jh hv.symm
  have b : Ordinary (swapOp h v) := by simp [Ordinary,swapOp,legal,hv]
  have c : Ordinary (.portEdge h) := by simp [Ordinary,legal]
  simp only [word,List.forall_mem_append,List.forall_mem_singleton,a,b,c,and_self]

theorem word_small {j h v : Port} (hE : 3 ≤ E)
    (jh : j ≠ h) (jv : j ≠ v) (hv : h ≠ v) : Small E a (word j h v) := by
  have h := pow_cost (E:=E) (c:=3) (d:=0) hE a
  rw [Nat.pow_zero,Nat.mul_one] at h
  exact ⟨by rw [word_length]; exact Nat.le_trans (by decide) h,word_ordinary jh jv hv⟩

theorem word_eq (sz : b = dim p k r) (t : Taps p k) (t' : Taps p (s+k)) (β : Dye)
    (hp : 96 ≤ 3^p) {j h v : Port} (jh : j ≠ h) (jv : j ≠ v) (hv : h ≠ v)
    (i : Fin (2^s)) (x : State b) :
    Assembler.run (fire (extend sz s) t') β (word j h v) (pack (i,x)) =
      pack (i,controlled (CellBit sz j) (fire sz t β (.portEdge h)) x) := by
  rw [word,Assembler.run_append,pack_swap sz t' β _ _ hv,Assembler.run_append,
    pack_and sz t' β,Assembler.run_append,pack_edge sz t' β hp,Assembler.run_append,
    pack_and sz t' β,Assembler.run_append,pack_edge sz t' β hp,pack_swap sz t' β _ _ hv,
    edge_fire sz t β hp]
  exact congrArg (fun y => pack (i,y)) (six _ _ _ _ (bit_ne sz jh) (bit_ne sz jv)
    (bit_ne sz hv) (target_ne sz _ _) (target_ne sz _ _) (target_ne sz _ _) x)

theorem pulse_of_room (hE : 3 ≤ E) (sz : b = dim p k r) (t : Taps p k)
    (hp : 96 ≤ 3^p) (h : Port) : Pulse E a sz t (.portEdge h) := by
  obtain ⟨j,v,jh,jv,hv⟩ := choose_two h
  exact ⟨j,word j h v,word_small hE jh jv hv,fun β => edge_spare sz t β hp jh,
    fun β => word_eq sz t (grow a t) β hp jh jv hv⟩

theorem pulse (hE : 44 ≤ E) (sz : b = dim p k r) (t : Taps p k)
    (hp : 2*a+5 ≤ p) (h : Port) : Pulse E a sz t (.portEdge h) := by
  have hm : 96 ≤ 3^p := Nat.le_trans (by decide : 96 ≤ 3^5)
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact pulse_of_room (by omega) sz t hm h

#print axioms six
#print axioms edge_fire
#print axioms edge_spare
#print axioms swap_fire
#print axioms pack_target
#print axioms pack_exchange
#print axioms pack_edge
#print axioms pack_swap
#print axioms word_length
#print axioms word_ordinary
#print axioms word_small
#print axioms word_eq
#print axioms pulse_of_room
#print axioms pulse
end ReturnFocus.PortGate
