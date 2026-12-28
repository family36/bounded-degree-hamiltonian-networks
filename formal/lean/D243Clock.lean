import Bridge

/-!
Four phases share a single fixed list of data inputs per output row.
The first three leave the old clock unchanged, so the choice of address
is identical in all three factors. The fourth advances the old clock.
-/
namespace ReturnFocus.FourClock
open ClockCycle
open ReturnFocus.Bridge
open ReturnFocus.Wiring (Depends)

variable {w b d : Nat}

/-- The address update is allowed to depend on the old address alone. -/
def layer (advance : Fin (2^w) → Fin (2^w)) (P : Program w b)
    (x : State (w+b)) : State (w+b) :=
  let z := unpack (s:=w) (b:=b) x
  pack (advance z.1, P z.1 z.2)

/-- Uniformity in both the external choice and the clock address
    allows one list to serve all cases of a row. -/
theorem layer_rows {α : Type}
    (advance : α → Fin (2^w) → Fin (2^w)) (P : α → Program w b)
    (hs : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ d ∧
      ∀ a i, Depends (fun x => P a i x j) l) :
    ∀ j : Fin (w+b), ∃ l : List (Fin (w+b)), l.length ≤ w+d ∧
      ∀ a, Depends (fun x => layer (advance a) (P a) x j) l := by
  let clock := (List.finRange w).map (Fin.castAdd b)
  have len : clock.length = w := by simp [clock]
  have clockEq (x y : State (w+b)) (h : ∀ i ∈ clock, x i = y i) :
      (unpack (s:=w) (b:=b) x).1 = (unpack (s:=w) (b:=b) y).1 := by
    apply congrArg num
    funext i
    exact h _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
  intro j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨clock, by omega, ?_⟩
    intro a x y h
    simp only [layer, pack, Fin.addCases_left, clockEq x y h]
  | right j =>
    obtain ⟨l,hl,hdep⟩ := hs j
    refine ⟨clock ++ l.map (Fin.natAdd w), ?_, ?_⟩
    · rw [List.length_append, len, List.length_map]
      exact Nat.add_le_add_left hl _
    · intro a x y h
      have hc := clockEq x y (fun i hi => h _ (List.mem_append.mpr (.inl hi)))
      simp only [layer, pack, Fin.addCases_right, hc]
      exact hdep a _ _ _ (fun i hi =>
        h _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩))))

theorem net_rows (P : Program w b)
    (hs : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ d ∧
      ∀ i, Depends (fun x => P i x j) l) :
    Degree (net P) (w+d) := by
  have rows := layer_rows (d:=d) (fun _ : Unit => tick (Nat.two_pow_pos w))
    (fun _ => P) (by
      intro j
      obtain ⟨l,hl,h⟩ := hs j
      exact ⟨l,hl,fun _ => h⟩)
  intro j
  obtain ⟨l,hl,h⟩ := rows j
  exact ⟨l,hl,h ()⟩

def next (q : Fin (2^2)) (i : Fin (2^w)) : Fin (2^w) :=
  if q.val = 3 then tick (Nat.two_pow_pos w) i else i

def pick (A B C : Program w b) (q : Fin (2^2)) : Program w b :=
  if q.val = 0 then A else if q.val = 1 then B else if q.val = 2 then C else fun _ x => x

def four (A B C : Program w b) : Program 2 (w+b) :=
  fun q => layer (next q) (pick A B C q)

theorem four_pack (A B C : Program w b) (q : Fin (2^2)) (i : Fin (2^w)) (x : State b) :
    four A B C q (pack (i,x)) = pack (next q i, pick A B C q i x) := by
  simp only [four, layer, unpack_pack]

theorem exact_step (P A B C : Program w b)
    (he : ∀ i x, C i (B i (A i x)) = P i x) :
    Implements P (four A B C) := by
  intro x
  rw [← pack_unpack (s:=w) (b:=b) x]
  generalize unpack (s:=w) (b:=b) x = z
  obtain ⟨i,y⟩ := z
  let f := four A B C
  change f 3 (f 2 (f 1 (f 0 (pack (i,y))))) = net P (pack (i,y))
  unfold f
  rw [four_pack, four_pack, four_pack, four_pack, net, unpack_pack]
  change pack (tick (Nat.two_pow_pos w) i, C i (B i (A i y))) =
    pack (tick (Nat.two_pow_pos w) i, P i y)
  rw [he]

theorem full (P A B C : Program w b)
    (hp : Full (net P) (2^(w+b))) (he : ∀ i x, C i (B i (A i x)) = P i x) :
    Full (net (four A B C)) (2^(2+(w+b))) := by
  apply net_full
  unfold Good
  rw [show eval (four A B C) = net P from funext (exact_step P A B C he)]
  exact hp

theorem degree (A B C : Program w b)
    (hs : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ d ∧ j ∈ l ∧
      ∀ i, Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l) :
    Degree (net (four A B C)) (2+w+d) := by
  rw [Nat.add_assoc]
  apply net_rows
  apply layer_rows (fun q => next (w:=w) q) (pick A B C)
  intro j
  obtain ⟨l,hl,hj,h⟩ := hs j
  refine ⟨l,hl,?_⟩
  intro q i
  unfold pick
  split
  · exact (h i).1
  split
  · exact (h i).2.1
  split
  · exact (h i).2.2
  · exact fun _ _ e => e j hj

/-- The witness is the same physical one-step map in both conclusions. -/
theorem transform (P A B C : Program w b)
    (hp : Full (net P) (2^(w+b))) (he : ∀ i x, C i (B i (A i x)) = P i x)
    (hs : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 41 ∧ j ∈ l ∧
      ∀ i, Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l) :
    Outcome (2+(w+b)) (2+w+41) :=
  ⟨net (four A B C), full P A B C hp he, degree A B C hs⟩

#check exact_step
#check transform
#print axioms exact_step
#print axioms full
#print axioms degree
#print axioms transform
end ReturnFocus.FourClock
