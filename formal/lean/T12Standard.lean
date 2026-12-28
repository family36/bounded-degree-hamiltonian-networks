import U11RouteJob
import U11Cut
import T12Gate
import T12Phase

/- The ring and idle instructions are old letters. Every other macro
   is translated with the same tree alphabet, before choosing a color. -/
namespace ReturnFocus.T12Standard
open ClockCycle Assembler Bridge
open SeedLower (Task Node Hooks)
open T12Access (Letter act)
open BeforeAfter (write guarded fan fan_length canon_load)

variable {p r : Nat}

/-- The complete guarded fan and both sweeps, including inverse steps. -/
theorem after (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (h₁ : 3^p ≤ 2^34) (h₂ : r ≤ 2^34) (hn : 7 ≤ Route.n p r) :
    ∃ u : List (Letter p r),
      u.length ≤ ((3^p-1)+(3^p-1)+(3^p-1)) * (ShearGate.cost (64+r) (3^p-1) * 415) ∧
      ∀ t β x, Assembler.run (act p r t) β u (Route.π p r x) =
        Route.π p r (Macro.eval (Carry.baseAssign p r hr hc) .after x) := by
  obtain ⟨q,hq⟩ := Ring.odd_power p
  have even : ∃ k, 3^p-1 = k+k := ⟨q,by omega⟩
  obtain ⟨u,hu,he⟩ := T12Gate.routed p r h₁ h₂
    (U11Route.compile_both (Carry.baseAssign p r hr hc) hn
      (guarded .opened (fan (3^p-1) false)) (U11Cut.cuts (3^p-1)))
  refine ⟨u,?_,fun t β x => ?_⟩
  · rw [guarded,List.length_map,fan_length,U11Cut.cuts_length,← Nat.add_assoc,
      Nat.mul_assoc] at hu
    exact hu
  · have h := he t β (Carry.unpack (k:=64+r) (m:=3^p-1) x)
    rw [Carry.pack_unpack,write,U11Cut.after_ok even,canon_load] at h
    exact h

def emit (u z : List (Letter p r)) (v : Task p r → List (Letter p r)) :
    Node p r → List (Letter p r)
  | .ring => [.inl .ring]
  | .after => z
  | .leaf l => v l
  | .before => u

/-- The same witnesses give a cost for the actual concatenation. -/
theorem expanded_length {J V : Nat} {w : List (Task p r)}
    {u z : List (Letter p r)} {v : Task p r → List (Letter p r)}
    (hw : Reduction.GoodCarry p r w)
    (hu : u.length ≤ (3^p-1) * J)
    (hz : z.length ≤ ((3^p-1)+(3^p-1)+(3^p-1)) * J)
    (hv : ∀ l, (v l).length ≤ V) :
    ((Assembler.base w).flatMap (emit u z v)).length ≤
      1 + ((3^p-1)+(3^p-1)+(3^p-1)+(3^p-1)) * J +
      Carry.carryBudget (64+r) (3^p-1) * V := by
  have hl := Nat.le_trans (Wiring.flat_length w v V hv) (Nat.mul_le_mul_right V hw.1)
  have order : (Assembler.base w).flatMap (emit u z v) =
      .inl .ring :: (z ++ (w.flatMap v ++ u)) := by
    simp only [Assembler.base,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
      List.flatMap_map,emit,List.append_nil,List.singleton_append]
  rw [order,List.length_cons,List.length_append,List.length_append,Nat.add_mul]
  omega

/-- Choose one expansion for all taps, colors and data. -/
theorem macros (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (h₁ : 3^p ≤ 2^34) (h₂ : r ≤ 2^34) (hn : 7 ≤ Route.n p r)
    {w : List (Task p r)} (hw : Reduction.GoodCarry p r w) :
    ∃ E : Node p r → List (Letter p r),
      ((Assembler.base w).flatMap E).length ≤
        1 + ((3^p-1)+(3^p-1)+(3^p-1)+(3^p-1)) *
          (ShearGate.cost (64+r) (3^p-1) * 415) +
        Carry.carryBudget (64+r) (3^p-1) * (2496 * 415) ∧
      ∀ t β g x, Assembler.run (act p r t) β (E g) (Route.π p r x) =
        Route.π p r (Macro.eval (Carry.baseAssign p r hr hc) g x) := by
  obtain ⟨u,hu,eu⟩ := T12Gate.realizes p r h₁ h₂
    (ShearGate.before (Carry.baseAssign p r hr hc) hn)
  rw [Nat.mul_assoc] at hu
  obtain ⟨z,hz,ez⟩ := after hr hc h₁ h₂ hn
  let v := fun l => Classical.choose (T12Gate.leaf p r h₁ h₂ l)
  have hv (l) := Classical.choose_spec (T12Gate.leaf p r h₁ h₂ l)
  refine ⟨emit u z v,expanded_length hw hu hz (fun l => (hv l).1),?_⟩
  intro t β g x
  cases g with
  | ring => exact SeedRing.seed_piece hr hc t β x
  | after => exact ez t β x
  | leaf l => exact (hv l).2 t β x
  | before => exact eu t β x

/-- Logical padding and physical padding use the same clock width.
The final eight phases use the very word and color of the full cycle. -/
theorem cycle (hp : 7 ≤ p) (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64))
    (h₁ : 3^p ≤ 2^34) (h₂ : r ≤ 2^34)
    (logical : Carry.carryBudget (64+r) (3^p-1) + 3 ≤ 2^126)
    (physical : 1 + ((3^p-1)+(3^p-1)+(3^p-1)+(3^p-1)) *
      (ShearGate.cost (64+r) (3^p-1) * 415) +
      Carry.carryBudget (64+r) (3^p-1) * (2496 * 415) ≤ 2^126) :
    Target.Realizable (3+(126+(2*3^p+64+r))) (3+126+24) := by
  have hn : 7 ≤ Route.n p r := by
    have h : 7 ≤ 3^p := Nat.le_trans (show 7 ≤ 3^7 by decide)
      (Nat.pow_le_pow_right (by decide) hp)
    exact Nat.le_trans h (by unfold Route.n Carry.size Carry.rest; omega)
  obtain ⟨w,hw⟩ := Reduction.has_carry p r
  obtain ⟨E,len,he⟩ := macros hr hc h₁ h₂ hn hw
  let a := Carry.baseAssign p r hr hc
  have fit : (Carry.schedule a w).length ≤ 2^126 := by
    rw [Carry.schedule_length]
    exact Nat.le_trans (Nat.add_le_add_right hw.1 3) logical
  have hm (x) : eval (Carry.indexed 126 (Carry.schedule a w)) x =
      Carry.enc a (increment _ (Carry.dec a x)) := by
    rw [Carry.eval_indexed _ _ fit,Carry.schedule,Carry.runOps,Carry.runOps,
      Carry.runOps_append,Carry.runOps_leaf,hw.2]
    obtain ⟨q,hq⟩ := Ring.odd_power p
    exact Carry.rotated a ⟨q,by omega⟩ x
  let A := act p r (Hooks p)
  obtain ⟨e,d,hde,hed,prod⟩ := assemble_seed a w A (.inl .nop) E
    (Route.π p r) (Route.ρ p r) (Route.ρπ p r) (Route.πρ p r)
    fit (Nat.le_trans len physical) (PhysicalRing.nop (Route.sz p r) (Hooks p))
    hm (fun β g _ => he (Hooks p) β g)
  let P := make 126 A (.inl .nop) ((Assembler.base w).flatMap E)
  let β : Dye := fun _ => false
  have full := net_full (interp P β) (Tower.base _ e d hde hed (prod β)).good
  rw [← Reduction.width_eq p r]
  refine T12Phase.split_bound (Route.sz p r) (Hooks p) P (fun _ _ => rfl) ?_ β full
  intro j
  obtain ⟨l,hl,h⟩ := T12Tree.support (Route.sz p r) j
  exact ⟨l,hl,fun _ g => h g⟩

#check U11Route.compile_both
#print axioms U11Route.compile_both
#check U11Cut.after_ok
#print axioms U11Cut.after_ok
#check T12Gate.routed
#print axioms T12Gate.routed
#check ShearGate.before
#print axioms ShearGate.before
#check T12Gate.realizes
#print axioms T12Gate.realizes
#check T12Gate.leaf
#print axioms T12Gate.leaf
#check SeedRing.seed_piece
#print axioms SeedRing.seed_piece
#check Assembler.assemble_seed
#print axioms Assembler.assemble_seed
#check T12Tree.support
#print axioms T12Tree.support
#check T12Phase.split_bound
#print axioms T12Phase.split_bound
#check after
#print axioms after
#check emit
#print axioms emit
#check expanded_length
#print axioms expanded_length
#check macros
#print axioms macros
#check cycle
#print axioms cycle

end ReturnFocus.T12Standard
