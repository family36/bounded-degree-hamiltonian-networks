import D300FetchPlan

/- Agreement with the actual eight-entry physical plan, including an
   absent gate, padding, and an address beyond the end of the slot. -/
namespace ReturnFocus.D300Fetch
open Formula (Bits)
open Locality (Op Pin Port)
open D300Cert (Within)
open D300Formula (Raw)
open Route (Pos site exchange central reflOp)
open AlignedRoute (stride accessAt lookup)

variable {p r h n : Nat} {R : Bits n → Prop} {z : Bits n → Nat} {α : Type}

def emit (o k : Nat) : Borrow.Gate (Pos p r) → Op
  | .neg i => mux (accessAt 0 i o) .nop .nop (center (central (.neg 0)) o) k
  | .cx a i =>
    let a' := exchange (.y 0) i a
    mux (accessAt 0 i o) (accessAt 1 a' o) .nop (center (central (.cx 1 0)) o) k
  | .ccx a b i =>
    let a' := exchange (.y 0) i a
    let b' := exchange (.y 1) a' (exchange (.y 0) i b)
    mux (accessAt 0 i o) (accessAt 1 a' o) (accessAt 2 b' o)
      (center (central (.ccx 1 2 0)) o) k

theorem lookup_eq (g : AlignedRoute.Gate p r) (j : Nat) :
    lookup p r (some g) j =
      emit (j % stride p) (j / stride p) (Route.rename (site p r) g) := by
  simp only [lookup]
  generalize j / stride p = k
  cases g <;> match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | k+8 =>
    rw [List.getElem?_eq_none (by rw [AlignedRoute.parts_length]; omega)]
    rfl

def swaps (u : Port) : List Op :=
  [.swap (.y u) .lo,.swap (.y u) .hi,.swap (.y u) .head] ++
    (List.finRange 64).map (fun v => .swap (.y u) (.y v))

def candidates : List Op :=
  ((swaps 0 ++ swaps 1) ++ swaps 2) ++
    [reflOp false false,reflOp false true,reflOp true false,reflOp true true,
     central (.neg 0),central (.cx 1 0),central (.ccx 1 2 0)]

theorem count : candidates.length = 208 := by simp [candidates,swaps]

theorem swap_mem (u : Port) (v : Pin) : Op.swap (.y u) v ∈ swaps u := by
  rw [swaps,List.mem_append]
  cases v with
  | y w => exact .inr (List.mem_map.mpr ⟨w,List.mem_finRange w,rfl⟩)
  | lo | hi | head => exact .inl (by simp)

theorem access_mem (u : Port) (hu : u = 0 ∨ u = 1 ∨ u = 2) (s : Pos p r) (o : Nat)
    (hn : accessAt u s o ≠ .nop) : accessAt u s o ∈ candidates := by
  rw [candidates,List.mem_append]
  rcases access_cases u s o hn with ⟨v,_,e⟩|⟨d,b,e⟩
  · rw [e]
    left
    rw [List.mem_append,List.mem_append]
    rcases hu with rfl|rfl|rfl
    · exact .inl (.inl (swap_mem _ _))
    · exact .inl (.inr (swap_mem _ _))
    · exact .inr (swap_mem _ _)
  · right
    rw [e]
    cases d <;> cases b <;> simp

theorem mux_mem (a b c d : Op) (o k : Nat)
    (ha : a ≠ .nop → a ∈ candidates)
    (hb : b ≠ .nop → b ∈ candidates)
    (hc : c ≠ .nop → c ∈ candidates)
    (hd : d ∈ candidates)
    (hn : mux a b c (center d o) k ≠ .nop) :
    mux a b c (center d o) k ∈ candidates := by
  rcases (mux_hit a b c (center d o) _ hn k).mp rfl with
    ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  · exact e ▸ hc (e.symm ▸ hn)
  · exact e ▸ hb (e.symm ▸ hn)
  · exact e ▸ ha (e.symm ▸ hn)
  · have h : center d o ≠ .nop := e.symm ▸ hn
    rw [← e]
    by_cases ho : o = 0
    · simpa [center,ho] using hd
    · simp [center,ho] at h

theorem emit_mem (o k : Nat) (g : Borrow.Gate (Pos p r))
    (hn : emit o k g ≠ .nop) : emit o k g ∈ candidates := by
  have idle : Op.nop ≠ .nop → Op.nop ∈ candidates := fun h => (h rfl).elim
  cases g with
  | neg i =>
    exact mux_mem _ _ _ _ o k (access_mem 0 (.inl rfl) i o) idle idle
      (List.mem_append.mpr (.inr (by simp))) hn
  | cx a i =>
    exact mux_mem _ _ _ _ o k (access_mem 0 (.inl rfl) i o)
      (access_mem 1 (.inr (.inl rfl)) _ o) idle
      (List.mem_append.mpr (.inr (by simp))) hn
  | ccx a b i =>
    exact mux_mem _ _ _ _ o k (access_mem 0 (.inl rfl) i o)
      (access_mem 1 (.inr (.inl rfl)) _ o) (access_mem 2 (.inr (.inr rfl)) _ o)
      (List.mem_append.mpr (.inr (by simp))) hn

theorem lookup_mem (g : AlignedRoute.Slot p r) (j : Nat)
    (hn : lookup p r g j ≠ .nop) : lookup p r g j ∈ candidates := by
  cases g with
  | none => exact (hn rfl).elim
  | some g =>
    rw [lookup_eq] at hn ⊢
    exact emit_mem _ _ _ hn

#check lookup_mem
#print axioms lookup_eq
#print axioms count
#print axioms swap_mem
#print axioms access_mem
#print axioms mux_mem
#print axioms emit_mem
#print axioms lookup_mem
end ReturnFocus.D300Fetch
