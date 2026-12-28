import P8Rest
import P8Pins
import P8Partners
import P8Inverse

/-!
A cell backed by at least two real suffix wires. Its two transport
partners are already in the mask. The ring keeps both pairs in place.
-/
namespace ReturnFocus.P8Dense
open ClockCycle Bridge Locality P7Local P8Swap P8Core

variable {p k r : Nat}

def lines (t : Taps p k) (a : Cell p) (b : Bool) : List (Site p k r) :=
  .y 0 :: ((List.finRange 4).map (fun j => source t (.cell a b) (.pair j)) ++
    (List.finRange 16).map (fun j => source t (.cell a b) (.mask j)))

theorem length_lines (t : Taps p k) (a : Cell p) (b : Bool) :
    (lines (r := r) t a b).length = 21 := by
  simp only [lines, List.length_cons, List.length_append, List.length_map,
    List.length_finRange]

private theorem pair_mem (t : Taps p k) (a : Cell p) (b : Bool) (j : Fin 4) :
    source t (.cell a b) (.pair j) ∈ lines (r := r) t a b :=
  List.mem_cons.mpr (.inr (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))))

private theorem mask_mem (t : Taps p k) (a : Cell p) (b : Bool) (j : Fin 16) :
    source t (.cell a b) (.mask j) ∈ lines (r := r) t a b :=
  List.mem_cons.mpr (.inr (List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))))

theorem self_mem (t : Taps p k) (a : Cell p) (b : Bool) :
    Site.cell a b ∈ lines (r := r) t a b := by
  have h : residue p a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have he : source t (.cell a b : Site p k r) (.pair (if b then 1 else 0)) =
      .cell a b := by
    cases b <;> exact congrArg (fun c => Site.cell c _) h
  rw [← he]
  exact pair_mem t a b _

/-- Extra lines begin after every reserved Y destination. -/
theorem unreserved (a : Cell p) (ha : Active r a) (h : Port) :
    a.val ≠ reserved h := by
  obtain ⟨hn,hu,_⟩ := ha
  unfold idx at hu
  unfold reserved eligible
  have hh : h.val < 64 := h.isLt
  omega

theorem nonterminal (a : Cell p) (b : Bool) (ha : Active r a) (u : Pin) :
    terminal p k r u ≠ some (.cell a b) := by
  have hn : residue p 0 ≠ a := Ne.symm (active_ne ha)
  cases u with
  | head => simp only [terminal]; split <;> simp
  | _ => simp [terminal, hn]


private theorem plain (t : Taps p k) (β : Dye) (g : Op) (a : Cell p) (b : Bool)
    (ha : Active r a) (x y : Data p k r)
    (hi : x (Ji g (.cell a b)) = y (Ji g (.cell a b)))
    (hg : P8Port.Plain g) (hn : usesS g = false) :
    action t β g x (Ji g (.cell a b)) = action t β g y (Ji g (.cell a b)) := by
  simp only [Ji_cell, hn, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  apply P8Port.plain_nonterminal t β g _ x y hg hi (nonterminal a b ha)
  intro h u he
  cases he
  exact unreserved a ha h

theorem central (t : Taps p k) (a : Cell p) (b : Bool) (ha : Active r a)
    (g : Op) (β : Dye) (x y : Data p k r)
    (h : ∀ q, J g q ∈ lines t a b → x q = y q) :
    action t β g x (Ji g (.cell a b)) = action t β g y (Ji g (.cell a b)) := by
  have hi : x (Ji g (.cell a b)) = y (Ji g (.cell a b)) := by
    apply h
    rw [J_Ji]
    exact self_mem t a b
  cases g with
  | ring =>
    rw [Ji_ring] at hi ⊢
    simp only [J_ring] at h
    exact P7Mask.ring_eq t β _ x y hi (fun j => h _ (pair_mem t a b j))
      (fun j => h _ (mask_mem t a b j))
  | heavy c op =>
    cases hn : usesS (.heavy c op) with
    | true =>
      simp only [Ji_cell, hn, ↓reduceIte, S_active ha] at hi ⊢
      rw [tape_idle t β _ hn x, tape_idle t β _ hn y]
      exact hi
    | false =>
      simp only [Ji_cell, hn, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      refine rest t β a b c op x y hn ?_ hi ?_
      · intro u hu
        subst c
        apply h
        rw [J_guard]
        exact List.mem_cons.mpr (.inl rfl)
      · intro j u hu
        apply h
        simp only [J_tape, hn, Bool.false_eq_true, ↓reduceIte]
        rw [← hu]
        exact mask_mem t a b j
  | _ => exact plain t β _ a b ha x y hi True.intro rfl

/-- The active output needs one guard, four pair bits, and all sixteen
mask positions. Each of its two possible transport locations is included. -/
theorem good (t : Taps p k) (a : Cell p) (b : Bool) (ha : Active r a) :
    Good (r := r) t (.cell a b) := by
  have own := self_mem (r := r) t a b
  have moved : S (.cell a b) ∈ lines (r := r) t a b := by
    obtain ⟨j,hj,u,hu⟩ := active_move t ha b
    rw [hj, ← hu]
    exact mask_mem t a b u
  refine ⟨lines t a b, Nat.le_of_eq (length_lines t a b), own, ?_⟩
  intro g
  have hu : (if usesS g then S (.cell a b) else .cell a b) ∈
      lines (r := r) t a b := by split <;> assumption
  rw [U_cell, Ui_cell, V_cell, Vi_cell]
  exact ⟨hu, hu, own, own, central t a b ha g⟩

#check length_lines
#check self_mem
#check unreserved
#check nonterminal
#print axioms length_lines
#print axioms self_mem
#print axioms unreserved
#print axioms nonterminal
#print axioms plain
#check central
#print axioms central
#check good
#print axioms good
end ReturnFocus.P8Dense
