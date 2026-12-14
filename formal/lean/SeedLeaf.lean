import PinnedLeaf

/- Explicit target and selector routing for every carry leaf. Neither
   the auxiliary predicate lines nor the borrowed bit are existentially
   chosen. Only the first seven significance positions are searched. -/
namespace ReturnFocus.SeedLeaf
open ClockCycle
open ReturnFocus.CarryLeaf
variable {n r k m : Nat}

/-- Search a fixed list in a fixed order; there is no dependence on
    the content of the physical wires. -/
def unused (b : List (Fin n)) (z : Fin n) : List (Fin n) → Fin n
  | [] => z
  | i :: l => if i ∈ b then unused b z l else i

theorem exhausted (b : List (Fin n)) (z : Fin n) (l : List (Fin n))
    (h : unused b z l ∈ b) : l ⊆ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [unused] at h
    split at h
    next ha =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | he
      · exact ha
      · exact ih h he
    next ha => contradiction

def seven (hn : 7 ≤ n) : List (Fin n) :=
  (List.finRange 7).map (fun j => j.castLE hn)

def spare (hn : 7 ≤ n) (b : List (Fin n)) : Fin n :=
  unused b ⟨0,by omega⟩ (seven hn)

theorem spare_good (hn : 7 ≤ n) (b : List (Fin n)) (hb : b.length ≤ 6) :
    spare hn b ∉ b := by
  intro h
  have nd : (seven hn).Nodup := (List.nodup_finRange 7).map _ (by
    intro i j ne he
    exact ne (Fin.ext (congrArg (@Fin.val n) he)))
  have hx := nd.length_le_of_subset (exhausted b _ _ h)
  rw [seven,List.length_map,List.length_finRange] at hx
  omega

theorem spare_small (hn : 7 ≤ n) (b : List (Fin n)) : (spare hn b).val < 7 := by
  let z : Fin n := ⟨0,by omega⟩
  have aux (l : List (Fin n)) (hl : ∀ i ∈ l, i.val < 7) : (unused b z l).val < 7 := by
    induction l with
    | nil => exact Nat.zero_lt_succ _
    | cons i l ih =>
      rw [unused]
      split
      · exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      · exact hl _ List.mem_cons_self
  refine aux (seven hn) ?_
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  exact i.isLt

variable {t : Fin r → Fin n}

/-- Choose one dummy, excluding the real control and the operands. -/
def single (hn : 7 ≤ n) (hr : r ≤ 4) (a : Fin n) (ha : Away t a) (f : Bool → Bool) :
    Selector t := by
  let b := spare hn (a :: List.ofFn t)
  have h : b ∉ a :: List.ofFn t := spare_good hn _ (by simp; omega)
  rw [List.mem_cons,not_or] at h
  exact ⟨a,b,ha,(away_iff t b).mpr h.2, Ne.symm h.1, fun p => f p.1⟩

def padding (t : Fin r → Fin n) (hn : 7 ≤ n) (hr : r ≤ 4) : Selector t :=
  single hn hr (spare hn (List.ofFn t))
    ((away_iff _ _).mpr (spare_good hn _ (by rw [List.length_ofFn]; omega))) (fun _ => true)

def dirty (hn : 7 ≤ n) (c : Selector t) := spare hn (List.ofFn c.pos)

theorem dirty_away (hn : 7 ≤ n) (hr : r ≤ 4) (c : Selector t) :
    Away c.pos (dirty hn c) :=
  (away_iff _ _).mpr (spare_good hn _ (by rw [List.length_ofFn]; omega))

/-- The three-bit lower carry reads bit j just when j is strictly
    below both the predecessor and the target. Padding reads true. -/
def threeSel (w : Carry.Window n) (hn : 7 ≤ n) (j : Nat) :
    Selector (Triple.layout w).target :=
  if h : j < w.t then
    let a : Fin n := ⟨j,Nat.lt_trans h w.low.isLt⟩
    single hn (by decide) a (by
      intro i
      rcases three_cases i with rfl|rfl|rfl
      · exact Fin.ne_of_val_ne (Nat.ne_of_gt h)
      · exact Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt h))
      · exact Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_of_lt h) w.lt))) id
  else padding _ hn (by decide)

theorem three_read (w : Carry.Window n) (hn : 7 ≤ n) (j : Nat) (x : State n) :
    (threeSel w hn j).f ((threeSel w hn j).pair x) = w.block.readAt j x := by
  unfold threeSel
  by_cases h : j < w.t
  · rw [dite_eq_left h,Carry.Block.readAt,dite_eq_left h]; rfl
  · rw [dite_eq_right h,Carry.Block.readAt,dite_eq_right h]; rfl

/-- The four-bit correction checks, in order, the k auxiliary bits and
    the m non-target rows. The row being patched is a true predicate. -/
def fourTest (k : Nat) (i : Fin m) (hn : 7 ≤ Carry.size k m) (j : Fin (k+m)) :
    Selector (Quad.pos k i) :=
  Fin.addCases (motive:=fun _ => Selector (Quad.pos k i))
    (fun u => single hn (by decide) (Quad.aux m u) (Quad.aux_off k i u) id)
    (fun u => if h : u = i then padding _ hn (by decide) else
      ⟨Quad.lo k u,Quad.hi k u,(Quad.other_off k i u h).1,(Quad.other_off k i u h).2,
        Quad.diff k u u,Carry.test i.val u⟩) j

theorem four_test (k : Nat) (i : Fin m) (hn : 7 ≤ Carry.size k m)
    (j : Fin (k+m)) (x : Carry.Data k m) :
    (fourTest k i hn j).f ((fourTest k i hn j).pair (Carry.pack x)) =
      (Carry.patchBlock k i).tests x j := by
  cases j using Fin.addCases with
  | left u =>
    simp only [fourTest,Fin.addCases_left,single,Selector.pair,id,Quad.aux_get,
      Carry.patchBlock,Carry.join]
  | right u =>
    by_cases he : u = i
    · simp only [fourTest,Fin.addCases_right,dite_eq_left he,Carry.patchBlock,
        Carry.join,ite_eq_left he]
      rfl
    · simp only [fourTest,Fin.addCases_right,dite_eq_right he,Selector.pair,Quad.lo_get,
        Quad.hi_get,Carry.patchBlock,Carry.join,ite_eq_right he]

def fourSel (k : Nat) (i : Fin m) (hn : 7 ≤ Carry.size k m) (j : Nat) :
    Selector (Quad.pos k i) :=
  if h : j < k+m then fourTest k i hn ⟨j,h⟩ else padding _ hn (by decide)

theorem four_read (k : Nat) (i : Fin m) (hn : 7 ≤ Carry.size k m) (j : Nat)
    (x : Carry.Data k m) :
    (fourSel k i hn j).f ((fourSel k i hn j).pair (Carry.pack x)) =
      (Carry.patchBlock k i).readAt j x := by
  unfold fourSel
  by_cases h : j < k+m
  · rw [dite_eq_left h,Carry.Block.readAt,dite_eq_left h]
    exact four_test k i hn _ x
  · rw [dite_eq_right h,Carry.Block.readAt,dite_eq_right h]; rfl

#print axioms spare_good
#print axioms spare_small
#print axioms dirty_away
#print axioms three_read
#print axioms four_read

/- The chosen positions instantiate PinnedLeaf. The remaining local
    table lives on six or seven named wires, irrespective of width. -/
open ReturnFocus.PinnedLeaf
open Carry (size)

def word (hn : 7 ≤ size k m) : Carry.Leaf k m → Borrow.Word (Fin (size k m))
  | .three w (j,v) =>
    let c := threeSel w hn j
    installed (Triple.layout w) v c (dirty hn c)
  | .four i (j,v) =>
    let c := fourSel k i hn j
    installed (Quad.layout k i) v c (dirty hn c)
  | .lowNOT => [.neg 0]

theorem word_length (hn : 7 ≤ size k m) (l : Carry.Leaf k m) :
    (word hn l).length ≤ 2496 := by
  cases l with
  | three w l =>
    obtain ⟨j,v⟩ := l
    exact installed_length (Triple.layout w) v _ _ (by decide)
  | four i l =>
    obtain ⟨j,v⟩ := l
    exact installed_length (Quad.layout k i) v _ _ (by decide)
  | lowNOT => change 1 ≤ (2496:Nat); decide

theorem word_valid (hn : 7 ≤ size k m) (l : Carry.Leaf k m) :
    ∀ g ∈ word hn l, g.Valid := by
  cases l with
  | three w l =>
    obtain ⟨j,v⟩ := l
    let c := threeSel w hn j
    exact installed_valid (Triple.layout w) v c _ (dirty_away hn (by decide) c)
  | four i l =>
    obtain ⟨j,v⟩ := l
    let c := fourSel k i hn j
    exact installed_valid (Quad.layout k i) v c _ (dirty_away hn (by decide) c)
  | lowNOT =>
    intro g hg
    rw [word,List.mem_singleton] at hg
    subst g
    trivial

theorem word_ok (hn : 7 ≤ size k m) (l : Carry.Leaf k m) (x : State (size k m)) :
    Borrow.run (word hn l) x = l.act x := by
  cases l with
  | three w l =>
    obtain ⟨j,v⟩ := l
    let c := threeSel w hn j
    exact installed_run (Triple.layout w) j v c _ (dirty_away hn (by decide) c)
      (three_read w hn j) Leaf.three_inj x
  | four i l =>
    obtain ⟨j,v⟩ := l
    let c := fourSel k i hn j
    have he := installed_run (Quad.layout k i) j v c _ (dirty_away hn (by decide) c)
      (four_read k i hn j) Leaf.four_inj (Carry.unpack (k:=k) (m:=m) x)
    rw [Carry.pack_unpack] at he
    exact he
  | lowNOT =>
    funext j
    simp only [word,Carry.Leaf.act,Borrow.run,Borrow.Gate.act,Borrow.flip]
    by_cases he : j = 0
    · subst j; simp
    · simp only [he,ite_false]

theorem three_at (hn : 7 ≤ size k m) (w : Carry.Window (size k m)) (j : Nat)
    (v : Guard.Frame Carry.Three) (i : Nat) :
    (word hn (Carry.Leaf.three w (j,v)))[i]? =
      let c := threeSel w hn j
      ((Leaf.lower (Leaf.gated Leaf.three v c.f))[i]?).map
        (rename (c.pin (dirty hn c))) :=
  installed_at (Triple.layout w) v (threeSel w hn j) _ i

theorem four_at (hn : 7 ≤ size k m) (w : Fin m) (j : Nat)
    (v : Guard.Frame Carry.Four) (i : Nat) :
    (word hn (Carry.Leaf.four w (j,v)))[i]? =
      let c := fourSel k w hn j
      ((Leaf.lower (Leaf.gated Leaf.four v c.f))[i]?).map
        (rename (c.pin (dirty hn c))) :=
  installed_at (Quad.layout k w) v (fourSel k w hn j) _ i

#print axioms word_length
#print axioms word_valid
#print axioms word_ok
#print axioms three_at
#print axioms four_at
end ReturnFocus.SeedLeaf
