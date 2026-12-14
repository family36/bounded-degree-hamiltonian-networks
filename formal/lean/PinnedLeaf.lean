import CarryLeaf

/-! A deterministic named-gate expansion for either physical Leaf layout.
No classical witness is selected.  The sole temporary line d and both
predicate lines are given by the caller. -/
namespace ReturnFocus.PinnedLeaf
open ClockCycle CarryLeaf
variable {n r q : Nat} {X α : Type}
variable {b : Carry.Block X α q} {code : X → State n} {repr : α → State r}

def installed (l : Layout b code repr) (v : Guard.Frame α) (c : Selector l.target)
    (d : Fin n) : Borrow.Word (Fin n) :=
  (Leaf.lower (Leaf.gated repr v c.f)).map (rename (c.pin d))

theorem installed_length (l : Layout b code repr) (v : Guard.Frame α) (c : Selector l.target)
    (d : Fin n) (hr : r ≤ 4) : (installed l v c d).length ≤ 2496 := by
  rw [installed,List.length_map]
  have ht := Leaf.lower_size (Leaf.gated repr v c.f) (by omega)
  have := Leaf.gated_size repr v c.f
  omega

theorem installed_valid (l : Layout b code repr) (v : Guard.Frame α) (c : Selector l.target)
    (d : Fin n) (hd : Away c.pos d) : ∀ g ∈ installed l v c d, g.Valid :=
  map_valid _ (c.pin_inj l.inj d hd) _ (Leaf.lower_valid _)

theorem installed_at (l : Layout b code repr) (v : Guard.Frame α) (c : Selector l.target)
    (d : Fin n) (i : Nat) : (installed l v c d)[i]? =
      ((Leaf.lower (Leaf.gated repr v c.f))[i]?).map (rename (c.pin d)) :=
  List.getElem?_map

theorem installed_run (l : Layout b code repr) (j : Nat) (v : Guard.Frame α)
    (c : Selector l.target) (d : Fin n) (hd : Away c.pos d)
    (hc : ∀ x, c.f (c.pair (code x)) = b.readAt j x) (hirepr : Function.Injective repr)
    (x : X) : Borrow.run (installed l v c d) (code x) = code (b.run [(j,v)] x) := by
  let w := Leaf.lower (Leaf.gated repr v c.f)
  have hi := c.pin_inj l.inj d hd
  change Borrow.run (w.map (rename (c.pin d))) (code x) = _
  let y := if c.f (c.pair (code x)) then Guard.act v (b.get x) else b.get x
  have step : b.run [(j,v)] x = b.put x y := by
    unfold y
    rw [hc,Carry.Block.run,Carry.Block.run]
    cases b.readAt j x with
    | false => exact (b.keep x).symm
    | true => rfl
  have hp : c.pair (code (b.put x y)) = c.pair (code x) :=
    Prod.ext (l.fixed x y _ c.ha) (l.fixed x y _ c.hb)
  have eq : read (c.pin d) (Borrow.run (w.map (rename (c.pin d))) (code x)) =
      read (c.pin d) (code (b.put x y)) := by
    unfold w
    rw [read_run _ hi,c.snapshot,c.snapshot,l.get,l.get,b.fetch,hp,
      l.fixed x y d (c.away_target d hd),Leaf.lower_ok,Leaf.gated_ok repr hirepr]
  rw [step]
  funext i
  by_cases h : ∃ u, c.pin d u = i
  · obtain ⟨u,rfl⟩ := h
    exact congrFun eq u
  · have ha : Away (c.pin d) i := fun u he => h ⟨u,he⟩
    rw [off_run _ _ _ _ ha,l.fixed x y i (c.pin_away d i ha)]

#print axioms installed_length
#print axioms installed_valid
#print axioms installed_at
#print axioms installed_run
end ReturnFocus.PinnedLeaf
