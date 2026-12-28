import D243Clock

/-!
An outer clock with eight phases. The five data operations all read the
same old address. Phases 5 and 6 hold the old state, and phase 7 advances
the old address while holding the data. All phase numbers start at zero.
-/
namespace ReturnFocus.EightClock
open ClockCycle
open ReturnFocus.Bridge
open ReturnFocus.Wiring (Depends)

variable {w b d : Nat}

def next (q : Fin (2^3)) (i : Fin (2^w)) : Fin (2^w) :=
  if q.val = 7 then tick (Nat.two_pow_pos w) i else i

def pick (A B C D E : Program w b) (q : Fin (2^3)) : Program w b :=
  if q.val = 0 then A else if q.val = 1 then B else if q.val = 2 then C
  else if q.val = 3 then D else if q.val = 4 then E else fun _ x => x

def eight (A B C D E : Program w b) : Program 3 (w+b) :=
  fun q => FourClock.layer (next q) (pick A B C D E q)

/-- Each data row has one support list shared across all addresses and phases.
The row's own position supplies the value for all three data holds. -/
theorem degree (A B C D E : Program w b)
    (hs : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ d ∧ j ∈ l ∧
      ∀ i, Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l ∧ Depends (fun x => D i x j) l ∧
        Depends (fun x => E i x j) l) :
    Degree (net (eight A B C D E)) (3+w+d) := by
  rw [Nat.add_assoc]
  apply FourClock.net_rows
  apply FourClock.layer_rows (fun q => next (w:=w) q) (pick A B C D E)
  intro j
  obtain ⟨l,hl,hj,h⟩ := hs j
  refine ⟨l,hl,?_⟩
  intro q i
  obtain ⟨hA,hB,hC,hD,hE⟩ := h i
  unfold pick
  split
  · exact hA
  split
  · exact hB
  split
  · exact hC
  split
  · exact hD
  split
  · exact hE
  · exact fun _ _ e => e j hj

theorem eight_pack (A B C D E : Program w b) (q : Fin (2^3)) (i : Fin (2^w))
    (x : State b) :
    eight A B C D E q (pack (i,x)) = pack (next q i, pick A B C D E q i x) := by
  simp only [eight, FourClock.layer, unpack_pack]

/-- One lap, including both holds and the final old-clock tick. -/
theorem eval_pack (A B C D E : Program w b) (i : Fin (2^w)) (x : State b) :
    eval (eight A B C D E) (pack (i,x)) =
      pack (tick (Nat.two_pow_pos w) i, E i (D i (C i (B i (A i x))))) := by
  let f := eight A B C D E
  change f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 (pack (i,x))))))))) = _
  unfold f
  simp only [eight_pack]
  rfl

theorem exact_step (P A B C D E : Program w b)
    (he : ∀ i x, E i (D i (C i (B i (A i x)))) = P i x) :
    Implements P (eight A B C D E) := by
  intro x
  rw [← pack_unpack (s:=w) (b:=b) x]
  generalize unpack (s:=w) (b:=b) x = z
  obtain ⟨i,y⟩ := z
  rw [eval_pack, he, net, unpack_pack]
  rfl

/-- Fullness holds from every initial phase and every old state. -/
theorem full (P A B C D E : Program w b)
    (hp : Full (net P) (2^(w+b)))
    (he : ∀ i x, E i (D i (C i (B i (A i x)))) = P i x) :
    Full (net (eight A B C D E)) (2^(3+(w+b))) := by
  apply net_full
  unfold Good
  rw [show eval (eight A B C D E) = net P from funext (exact_step P A B C D E he)]
  exact hp

/-- The same physical step map witnesses the cycle and support claims. -/
theorem transform (P A B C D E : Program w b)
    (hp : Full (net P) (2^(w+b)))
    (he : ∀ i x, E i (D i (C i (B i (A i x)))) = P i x)
    (hs : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 21 ∧ j ∈ l ∧
      ∀ i, Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l ∧ Depends (fun x => D i x j) l ∧
        Depends (fun x => E i x j) l) :
    Outcome (3+(w+b)) (3+w+21) :=
  ⟨net (eight A B C D E), full P A B C D E hp he, degree A B C D E hs⟩

#check degree
#check eight_pack
#check eval_pack
#check exact_step
#check full
#check transform
#print axioms degree
#print axioms eight_pack
#print axioms eval_pack
#print axioms exact_step
#print axioms full
#print axioms transform
end ReturnFocus.EightClock
