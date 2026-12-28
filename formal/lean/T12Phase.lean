import P8Local
import D224Clock
import D299Bridge

/- The old address is fixed for the first five phases. At an address
   carrying a new letter we replace all five operations, including the
   four surrounding operations, without using any factor of a nop. -/
namespace ReturnFocus.T12Phase
open ClockCycle Bridge Locality Wiring

variable {Γ : Type} {p k r w b : Nat}

def branch (P : Word (Op ⊕ Γ) w b) (old : Program w b)
    (fresh : Γ → State b → State b) : Program w b :=
  fun i => match P.name i with
    | .inl _ => old i
    | .inr a => fresh a

theorem split_mixed (sz : b = dim p k r) (t : Taps p k) (P : Word (Op ⊕ Γ) w b)
    (hold : ∀ β a, P.act β (.inl a) = (machine sz t id).act β a)
    (hnew : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 3 ∧
      ∀ β a, Depends (fun x => P.act β (.inr a) x j) (j :: l))
    (β : Dye) :
    ∃ A B C D E : Program w b, (∀ i x, E i (D i (C i (B i (A i x)))) =
      interp P β i x) ∧
      (∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 24 ∧ j ∈ l ∧ ∀ i,
        Depends (fun x => A i x j) l ∧ Depends (fun x => B i x j) l ∧
        Depends (fun x => C i x j) l ∧ Depends (fun x => D i x j) l ∧
        Depends (fun x => E i x j) l) := by
  let proj : Fin (2^w) → Op := fun i => Sum.elim id (fun _ => .nop) (P.name i)
  obtain ⟨A,B,C,D,E,he,hs⟩ := P8Local.split_program sz t id proj β
  let keep : Γ → State b → State b := fun _ => id
  let mid : Γ → State b → State b := fun a => P.act β (.inr a)
  refine ⟨branch P A keep, branch P B keep, branch P C mid, branch P D keep,
    branch P E keep, ?_, ?_⟩
  · intro i x
    specialize he i x
    change E i (D i (C i (B i (A i x)))) = (machine sz t id).act β (proj i) x at he
    cases hi : P.name i with
    | inl a =>
      simp only [branch,interp,hi,hold]
      simpa only [proj,hi,Sum.elim,id_eq] using he
    | inr a => simp only [branch,interp,hi,keep,mid,id_eq]
  · intro j
    obtain ⟨l,hl,hj,ho⟩ := hs j
    obtain ⟨u,hu,hn⟩ := hnew j
    have self : j ∈ l ++ u := List.mem_append_left _ hj
    refine ⟨l ++ u, ?_, self, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add hl hu
    intro i
    cases hi : P.name i with
    | inl a =>
      simp only [branch,hi]
      obtain ⟨hA,hB,hC,hD,hE⟩ := ho i
      have liftOld {f : State b → Bool} (h : Depends f l) : Depends f (l ++ u) :=
        fun x y agree => h x y fun z hz => agree z (List.mem_append_left _ hz)
      exact ⟨liftOld hA, liftOld hB, liftOld hC, liftOld hD, liftOld hE⟩
    | inr a =>
      simp only [branch,hi,keep,mid,id_eq]
      have same : Depends (fun x : State b => x j) (l ++ u) :=
        fun _ _ agree => agree j self
      refine ⟨same,same,?_,same,same⟩
      intro x y agree
      apply hn β a x y
      intro z hz
      apply agree
      rcases List.mem_cons.mp hz with rfl | hz
      · exact self
      · exact List.mem_append_right _ hz

theorem split_bound (sz : b = dim p k r) (t : Taps p k) (P : Word (Op ⊕ Γ) w b)
    (hold : ∀ β a, P.act β (.inl a) = (machine sz t id).act β a)
    (hnew : ∀ j : Fin b, ∃ l : List (Fin b), l.length ≤ 3 ∧
      ∀ β a, Depends (fun x => P.act β (.inr a) x j) (j :: l))
    (β : Dye) (hf : Full (net (interp P β)) (2^(w+b))) :
    Target.Realizable (3+(w+b)) (3+w+24) := by
  obtain ⟨A,B,C,D,E,he,hs⟩ := split_mixed sz t P hold hnew β
  exact D299.from_degree (EightClock.full (interp P β) A B C D E hf he)
    (EightClock.degree A B C D E hs)

#check branch
#check split_mixed
#check split_bound
#print axioms branch
#print axioms split_mixed
#print axioms split_bound

end ReturnFocus.T12Phase
