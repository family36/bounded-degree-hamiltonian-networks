import Carry
import LeafHW

/-!
Physical lowering of the entire positioned carry word into NOT, CNOT and
Toffoli gates. One borrowed bit and all dummy predicate wires are chosen
from the existing data. No initialized ancillas or distant gate primitives
are needed for the local truth tables. Routing the resulting named gates
to a fixed port bank is still a separate obligation.
-/
namespace ReturnFocus.CarryLeaf
open ClockCycle

variable {n r q : Nat} {X α ι : Type}

/-! Transport a word on a few named pins to ambient wire positions. -/

def rename (e : ι → Fin n) : Borrow.Gate ι → Borrow.Gate (Fin n)
  | .neg i => .neg (e i)
  | .cx i j => .cx (e i) (e j)
  | .ccx i j k => .ccx (e i) (e j) (e k)

theorem rename_valid (e : ι → Fin n) (he : Function.Injective e)
    (g : Borrow.Gate ι) (h : g.Valid) : (rename e g).Valid := by
  cases g with
  | neg _ => trivial
  | cx i j => exact he.ne h
  | ccx i j k => exact ⟨he.ne h.1,he.ne h.2.1,he.ne h.2.2⟩

theorem map_valid (e : ι → Fin n) (he : Function.Injective e) (w : Borrow.Word ι)
    (h : ∀ g ∈ w, g.Valid) : ∀ g ∈ w.map (rename e), g.Valid := by
  intro g hg
  obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
  exact rename_valid _ he _ (h _ hg')

def read (e : ι → Fin n) (x : State n) : Borrow.State ι := fun i => x (e i)
def Away (e : ι → Fin n) (j : Fin n) := ∀ i, e i ≠ j

theorem rename_act [DecidableEq ι] (e : ι → Fin n) (he : Function.Injective e)
    (g : Borrow.Gate ι) (x : State n) :
    read e ((rename e g).act x) = g.act (read e x) := by
  funext j
  have iff (i : ι) : (e j = e i) ↔ j = i := ⟨fun h => he h,congrArg e⟩
  cases g <;> simp only [read,rename,Borrow.Gate.act,Borrow.flip,iff]

theorem read_run [DecidableEq ι] (e : ι → Fin n) (he : Function.Injective e)
    (w : Borrow.Word ι) (x : State n) :
    read e (Borrow.run (w.map (rename e)) x) = Borrow.run w (read e x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => rw [List.map_cons,Borrow.run,ih,rename_act e he]; rfl

theorem off_run (e : ι → Fin n) (w : Borrow.Word ι) (x : State n) (j : Fin n)
    (hj : Away e j) : Borrow.run (w.map (rename e)) x j = x j := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons,Borrow.run,ih]
    have h (i : ι) := Ne.symm (hj i)
    cases g <;> simp only [rename,Borrow.Gate.act,Borrow.flip,h,ite_false]

theorem fresh (s : List (Fin n)) (hs : s.length < n) : ∃ j : Fin n, j ∉ s := by
  apply Classical.byContradiction
  intro h
  have hsub : List.finRange n ⊆ s := by
    intro j _
    exact Classical.byContradiction (fun hj => h ⟨j,hj⟩)
  have hle := (List.nodup_finRange n).length_le_of_subset hsub
  rw [List.length_finRange] at hle
  exact Nat.not_lt_of_ge hle hs

theorem away_iff (e : Fin r → Fin n) (j : Fin n) :
    Away e j ↔ j ∉ List.ofFn e := by
  simp only [Away, List.mem_ofFn,not_exists]

/-! Selector witnesses name actual physical positions. Dummy pins are
ordinary, pairwise distinct and disjoint from the target. -/

structure Selector (t : Fin r → Fin n) where
  a : Fin n
  b : Fin n
  ha : Away t a
  hb : Away t b
  ne : a ≠ b
  f : Carry.Pair → Bool

variable {t : Fin r → Fin n}
namespace Selector

def pair (c : Selector t) (x : State n) : Carry.Pair := (x c.a,x c.b)

theorem unary (t : Fin r → Fin n) (hn : r+2 ≤ n) (a : Fin n) (ha : Away t a)
    (f : Bool → Bool) : ∃ c : Selector t, ∀ x, c.f (c.pair x) = f (x a) := by
  obtain ⟨b,hb⟩ := fresh (a::List.ofFn t) (by simp only [List.length_cons,List.length_ofFn]; omega)
  rw [List.mem_cons,not_or] at hb
  exact ⟨⟨a,b,ha,(away_iff t b).mpr hb.2,Ne.symm hb.1,fun y => f y.1⟩,fun _ => rfl⟩

theorem pad (t : Fin r → Fin n) (hn : r+2 ≤ n) :
    ∃ c : Selector t, ∀ x, c.f (c.pair x) = true := by
  obtain ⟨a,ha⟩ := fresh (List.ofFn t) (by rw [List.length_ofFn]; omega)
  exact unary t hn a ((away_iff t a).mpr ha) (fun _ => true)

def extra (c : Selector t) : Fin 2 → Fin n := fun i => if i.val = 0 then c.a else c.b

theorem extra_inj (c : Selector t) : Function.Injective c.extra := by
  intro i j h
  unfold extra at h
  split at h <;> split at h
  · apply Fin.ext; omega
  · exact False.elim (c.ne h)
  · exact False.elim (c.ne h.symm)
  · apply Fin.ext; omega

theorem extra_away (c : Selector t) (i : Fin 2) : Away t (c.extra i) := by
  unfold extra; split
  · exact c.ha
  · exact c.hb

def pos (c : Selector t) : Fin (r+2) → Fin n :=
  Fin.addCases (motive := fun _ => Fin n) t c.extra

theorem pos_inj (c : Selector t) (ht : Function.Injective t) : Function.Injective c.pos := by
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [pos,Fin.addCases_left,Fin.addCases_right] at h
  · exact congrArg _ (ht h)
  · exact False.elim (c.extra_away _ _ h)
  · exact False.elim (c.extra_away _ _ h.symm)
  · exact congrArg _ (c.extra_inj h)

def pin (c : Selector t) (d : Fin n) : Leaf.Wire (r+2) → Fin n
  | none => d
  | some i => c.pos i

theorem pin_inj (c : Selector t) (ht : Function.Injective t)
    (d : Fin n) (hd : Away c.pos d) : Function.Injective (c.pin d) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact False.elim (hd _ h.symm)
  · exact False.elim (hd _ h)
  · exact congrArg some (c.pos_inj ht h)

theorem fresh_dirty (c : Selector t) (hn : r+3 ≤ n) : ∃ d, Away c.pos d := by
  obtain ⟨d,h⟩ := fresh (List.ofFn c.pos) (by rw [List.length_ofFn]; exact hn)
  exact ⟨d,(away_iff _ _).mpr h⟩

theorem away_target (c : Selector t) (j : Fin n) (h : Away c.pos j) : Away t j := by
  intro i
  simpa only [pos,Fin.addCases_left] using h (i.castAdd 2)

theorem pin_away (c : Selector t) (d j : Fin n) (h : Away (c.pin d) j) : Away t j :=
  c.away_target j (fun i => h (some i))

theorem snapshot (c : Selector t) (d : Fin n) (x : State n) :
    read (c.pin d) x = Leaf.initial (Leaf.pack (read t x) (c.pair x)) (x d) := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    cases i using Fin.addCases with
    | left i => simp only [read,pin,pos,Leaf.initial,Leaf.pack,Fin.addCases_left]
    | right j =>
      simp only [read,pin,pos,Leaf.initial,Leaf.pack,Fin.addCases_right,pair,extra]
      split <;> rfl

end Selector

/-! A block has to exhibit its coordinates both for reading and for
bounding writes. No assumption on the total permutation is made. -/
structure Layout (b : Carry.Block X α q) (code : X → State n) (repr : α → State r) where
  target : Fin r → Fin n
  inj : Function.Injective target
  get : ∀ x, read target (code x) = repr (b.get x)
  fixed : ∀ x y j, Away target j → code (b.put x y) j = code x j

def LocalHW (repr : α → State r) (v : Guard.Frame α) (f : Carry.Pair → Bool) :=
  ∃ w : Borrow.Word (Leaf.Wire (r+2)),
    w.length ≤ 2496 ∧ (∀ g ∈ w, g.Valid) ∧
    ∀ (y : α) (s : Carry.Pair) (d : Bool),
      Borrow.run w (Leaf.initial (Leaf.pack (repr y) s) d) =
      Leaf.initial (Leaf.pack (repr (if f s then Guard.act v y else y)) s) d

def Realizes {X : Type} (code : X → State n) (f : X → X) (cost : Nat) :=
  ∃ w : Borrow.Word (Fin n), w.length ≤ cost ∧ (∀ g ∈ w, g.Valid) ∧
    ∀ x, Borrow.run w (code x) = code (f x)

namespace Layout
variable {b : Carry.Block X α q} {code : X → State n} {repr : α → State r}

theorem place (l : Layout b code repr) (hn : r+3 ≤ n)
    (j : Nat) (v : Guard.Frame α) (c : Selector l.target)
    (hc : ∀ x, c.f (c.pair (code x)) = b.readAt j x) (hw : LocalHW repr v c.f) :
    Realizes code (b.run [(j,v)]) 2496 := by
  obtain ⟨d,hd⟩ := c.fresh_dirty hn
  obtain ⟨w,hlen,hvalid,hrun⟩ := hw
  have hi := c.pin_inj l.inj d hd
  refine ⟨w.map (rename (c.pin d)),by rw [List.length_map]; exact hlen,
    map_valid _ hi _ hvalid,?_⟩
  intro x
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
    rw [read_run _ hi,c.snapshot,c.snapshot,l.get,l.get,b.fetch,hp,
      l.fixed x y d (c.away_target d hd),hrun]
  rw [step]
  funext i
  by_cases h : ∃ u, c.pin d u = i
  · obtain ⟨u,rfl⟩ := h
    exact congrFun eq u
  · have ha : Away (c.pin d) i := fun u he => h ⟨u,he⟩
    rw [off_run _ _ _ _ ha,l.fixed x y i (c.pin_away d i ha)]

end Layout

theorem three_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
theorem four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

/-! The triple is encoded in order low, middle, upper by Leaf.three. -/
namespace Triple

def pos (w : Carry.Window n) (j : Fin 3) : Fin n :=
  if j.val = 0 then w.low else if j.val = 1 then w.mid else w.upper

theorem ordered (w : Carry.Window n) :
    w.low ≠ w.mid ∧ w.low ≠ w.upper ∧ w.mid ≠ w.upper := by
  have h := w.lt
  simp only [Carry.Window.low,Carry.Window.mid,Ne,Fin.ext_iff]
  omega

theorem inj (w : Carry.Window n) : Function.Injective (pos w) := by
  intro i j he
  obtain ⟨h₁,h₂,h₃⟩ := ordered w
  rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl <;>
    first | rfl | exact False.elim (h₁ he) | exact False.elim (h₁ he.symm)
          | exact False.elim (h₂ he) | exact False.elim (h₂ he.symm)
          | exact False.elim (h₃ he) | exact False.elim (h₃ he.symm)

def layout (w : Carry.Window n) : Layout w.block id Leaf.three where
  target := pos w
  inj := inj w
  get := by
    intro x
    funext i
    rcases three_cases i with rfl|rfl|rfl <;> rfl
  fixed := by
    intro x y j h
    have h₀ : j ≠ w.low := Ne.symm (h 0)
    have h₁ : j ≠ w.mid := Ne.symm (h 1)
    have h₂ : j ≠ w.upper := Ne.symm (h 2)
    simp only [id,Carry.Window.block,h₀,h₁,h₂,ite_false]

theorem selector (w : Carry.Window n) (hn : 6 ≤ n) (j : Nat) :
    ∃ c : Selector (layout w).target, ∀ x, c.f (c.pair x) = w.block.readAt j x := by
  by_cases h : j < w.t
  · let a : Fin n := ⟨j,Nat.lt_trans h w.low.isLt⟩
    have ha : Away (pos w) a := by
      intro i
      rcases three_cases i with rfl|rfl|rfl
      · exact Fin.ne_of_val_ne (Nat.ne_of_gt h)
      · exact Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt h))
      · exact Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_of_lt h) w.lt))
    obtain ⟨c,hc⟩ := Selector.unary (pos w) (by omega) a ha id
    refine ⟨c,fun x => (hc x).trans ?_⟩
    rw [Carry.Block.readAt,dite_eq_left h]
    rfl
  · obtain ⟨c,hc⟩ := Selector.pad (pos w) (by omega)
    refine ⟨c,fun x => (hc x).trans ?_⟩
    rw [Carry.Block.readAt,dite_eq_right h]

theorem place (w : Carry.Window n) (hn : 6 ≤ n) (j : Nat) (v : Guard.Frame Carry.Three) :
    Realizes id (w.block.run [(j,v)]) 2496 := by
  obtain ⟨c,hc⟩ := selector w hn j
  exact (layout w).place hn j v c hc (Leaf.carry_leaf v c.f)

end Triple

/-! Four-wire order required by Leaf.four:
chosen cell's low and high, then the distinguished cell's low and high. -/
namespace Quad
open Carry (size Data)
variable {k m : Nat}

def aux (m : Nat) (i : Fin k) : Fin (size k m) := (i.castAdd (m+m)).castSucc.castSucc
def lo (k : Nat) (i : Fin m) : Fin (size k m) := ((i.castAdd m).natAdd k).castSucc.castSucc
def hi (k : Nat) (i : Fin m) : Fin (size k m) := ((i.natAdd m).natAdd k).castSucc.castSucc
def top (k m : Nat) : Fin (size k m) := Fin.last _
def mate (k m : Nat) : Fin (size k m) := (Fin.last _).castSucc

theorem aux_get (x : Data k m) (i : Fin k) : Carry.pack x (aux m i) = x.aux i := by
  simp only [aux,Carry.pack,Carry.snoc,Fin.lastCases_castSucc,Carry.join,Fin.addCases_left]

theorem lo_get (x : Data k m) (i : Fin m) : Carry.pack x (lo k i) = (x.rows i).1 := by
  simp only [lo,Carry.pack,Carry.snoc,Fin.lastCases_castSucc,Carry.join,
    Fin.addCases_right,Fin.addCases_left]

theorem hi_get (x : Data k m) (i : Fin m) : Carry.pack x (hi k i) = (x.rows i).2 := by
  simp only [hi,Carry.pack,Carry.snoc,Fin.lastCases_castSucc,Carry.join,Fin.addCases_right]

theorem top_get (x : Data k m) : Carry.pack x (top k m) = x.top := by
  simp only [top,Carry.pack,Carry.snoc_last]

theorem mate_get (x : Data k m) : Carry.pack x (mate k m) = x.mate := by
  simp only [mate,Carry.pack,Carry.snoc,Fin.lastCases_castSucc,Fin.lastCases_last]

def pos (k : Nat) (i : Fin m) (j : Fin 4) : Fin (size k m) :=
  if j.val = 0 then lo k i else if j.val = 1 then hi k i else
  if j.val = 2 then top k m else mate k m

theorem diff (k : Nat) (i j : Fin m) : lo k i ≠ hi k j := by
  simp only [lo,hi,Ne,Fin.ext_iff,Fin.val_castSucc,Fin.val_natAdd,Fin.val_castAdd]
  omega

theorem inj (k : Nat) (i : Fin m) : Function.Injective (pos k i) := by
  intro a b h
  unfold pos at h
  split at h <;> repeat' first | split at h
  all_goals
    simp only [lo,hi,top,mate,Fin.ext_iff,Fin.val_castSucc,Fin.val_natAdd,
      Fin.val_last,Fin.val_castAdd,Carry.rest] at h
    apply Fin.ext
    omega

theorem aux_off (k : Nat) (i : Fin m) (j : Fin k) : Away (pos k i) (aux m j) := by
  intro a
  unfold pos
  split <;> repeat' first | split
  all_goals
    simp only [lo,hi,top,mate,aux,Ne,Fin.ext_iff,Fin.val_castSucc,Fin.val_natAdd,
      Fin.val_last,Fin.val_castAdd,Carry.rest]
    omega

theorem other_off (k : Nat) (i j : Fin m) (he : j ≠ i) :
    Away (pos k i) (lo k j) ∧ Away (pos k i) (hi k j) := by
  have neq : j.val ≠ i.val := fun h => he (Fin.ext h)
  constructor <;> intro a <;> unfold pos <;> split <;> repeat' first | split
  all_goals
    simp only [lo,hi,top,mate,Ne,Fin.ext_iff,Fin.val_castSucc,Fin.val_natAdd,
      Fin.val_last,Fin.val_castAdd,Carry.rest]
    omega

def layout (k : Nat) (i : Fin m) :
    Layout (Carry.patchBlock k i) Carry.pack Leaf.four where
  target := pos k i
  inj := inj k i
  get := by
    intro x
    funext j
    rcases four_cases j with rfl|rfl|rfl|rfl
    · exact lo_get x i
    · exact hi_get x i
    · exact top_get x
    · exact mate_get x
  fixed := by
    intro x y j h
    cases j using Fin.lastCases with
    | last => exact False.elim (h 2 rfl)
    | cast j =>
      cases j using Fin.lastCases with
      | last => exact False.elim (h 3 rfl)
      | cast j =>
        cases j using Fin.addCases (m:=k) (n:=m+m) with
        | left j => exact (aux_get _ j).trans (aux_get x j).symm
        | right j =>
          cases j using Fin.addCases (m:=m) (n:=m) with
          | left j =>
            have ne : j ≠ i := fun e => h 0 (by subst j; rfl)
            change Carry.pack _ (lo k j) = Carry.pack _ (lo k j)
            rw [lo_get,lo_get]
            simp only [Carry.patchBlock,ne,ite_false]
          | right j =>
            have ne : j ≠ i := fun e => h 1 (by subst j; rfl)
            change Carry.pack _ (hi k j) = Carry.pack _ (hi k j)
            rw [hi_get,hi_get]
            simp only [Carry.patchBlock,ne,ite_false]

theorem test_selector (k : Nat) (i : Fin m) (hn : 7 ≤ size k m) (j : Fin (k+m)) :
    ∃ c : Selector (pos k i), ∀ x : Data k m,
      c.f (c.pair (Carry.pack x)) = (Carry.patchBlock k i).tests x j := by
  cases j using Fin.addCases with
  | left j =>
    obtain ⟨c,hc⟩ := Selector.unary (pos k i) (by omega) (aux m j) (aux_off k i j) id
    refine ⟨c,fun x => (hc _).trans ?_⟩
    simp only [id,aux_get,Carry.patchBlock,Carry.join,Fin.addCases_left]
  | right j =>
    by_cases he : j = i
    · obtain ⟨c,hc⟩ := Selector.pad (pos k i) (by omega)
      refine ⟨c,fun x => (hc _).trans ?_⟩
      simp only [Carry.patchBlock,Carry.join,Fin.addCases_right,he,ite_true]
    · obtain ⟨hl,hh⟩ := other_off k i j he
      refine ⟨⟨lo k j,hi k j,hl,hh,diff k j j,Carry.test i.val j⟩,fun x => ?_⟩
      simp only [Selector.pair,lo_get,hi_get,Carry.patchBlock,Carry.join,Fin.addCases_right,he,ite_false]

theorem selector (k : Nat) (i : Fin m) (hn : 7 ≤ size k m) (j : Nat) :
    ∃ c : Selector (layout k i).target, ∀ x : Data k m,
      c.f (c.pair (Carry.pack x)) = (Carry.patchBlock k i).readAt j x := by
  by_cases h : j < k+m
  · obtain ⟨c,hc⟩ := test_selector k i hn ⟨j,h⟩
    refine ⟨c,fun x => (hc x).trans ?_⟩
    rw [Carry.Block.readAt,dite_eq_left h]
  · obtain ⟨c,hc⟩ := Selector.pad (pos k i) (by omega)
    refine ⟨c,fun x => (hc _).trans ?_⟩
    rw [Carry.Block.readAt,dite_eq_right h]

theorem place (k : Nat) (i : Fin m) (hn : 7 ≤ size k m) (j : Nat) (v : Guard.Frame Carry.Four) :
    Realizes Carry.pack ((Carry.patchBlock k i).run [(j,v)]) 2496 := by
  obtain ⟨c,hc⟩ := selector k i hn j
  exact (layout k i).place hn j v c hc (Leaf.correction_leaf v c.f)

end Quad

/-! Assemble all three leaf kinds on a single finite cube. -/
open Carry (size)
variable {k m : Nat}

theorem place_leaf (hn : 7 ≤ size k m) (l : Carry.Leaf k m) :
    Realizes id l.act 2496 := by
  cases l with
  | four i l =>
    rcases l with ⟨j,v⟩
    obtain ⟨w,hw,hv,he⟩ := Quad.place k i hn j v
    refine ⟨w,hw,hv,fun x => ?_⟩
    have h := he (Carry.unpack (k:=k) (m:=m) x)
    rw [Carry.pack_unpack] at h
    exact h
  | three w l =>
    rcases l with ⟨j,v⟩
    exact Triple.place w (by omega) j v
  | lowNOT =>
    refine ⟨[.neg 0],by change 1 ≤ (2496:Nat); decide,?_,?_⟩
    · intro g hg
      rw [List.mem_singleton] at hg
      subst g
      exact True.intro
    · intro x
      funext j
      simp only [id,Carry.Leaf.act,Borrow.run,Borrow.Gate.act,Borrow.flip]
      by_cases h : j = 0
      · subst j
        simp
      · simp only [h,ite_false]

theorem place_word (hn : 7 ≤ size k m) (ls : List (Carry.Leaf k m)) :
    Realizes id (Carry.play ls) (2496 * ls.length) := by
  induction ls with
  | nil => exact ⟨[],Nat.zero_le _,fun g h => False.elim (List.not_mem_nil h),fun _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨u,hu,vu,eu⟩ := place_leaf hn l
    obtain ⟨v,hv,vv,ev⟩ := ih
    refine ⟨u++v,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.mul_succ]
      omega
    · intro g hg
      rcases List.mem_append.mp hg with h|h
      · exact vu g h
      · exact vv g h
    · intro x
      rw [Borrow.run_append,eu,ev]
      rfl

theorem complete (k m : Nat) (hn : 7 ≤ size k m) :
    Realizes id (Carry.complete k m) (2496 * Carry.carryBudget k m) := by
  obtain ⟨ls,hls,hel⟩ := Carry.compile_complete k m
  obtain ⟨w,hw,hv,he⟩ := place_word hn ls
  refine ⟨w,Nat.le_trans hw (Nat.mul_le_mul_left _ hls),hv,?_⟩
  intro x
  rw [he,hel]

theorem run_gates (w : Borrow.Word (Fin n)) (x : State n) :
    Carry.runOps (w.map Borrow.Gate.act) x = Borrow.run w x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => rw [List.map_cons,Carry.runOps,ih]; rfl

def schedule (a : Carry.Assign k m) (w : Borrow.Word (Fin (size k m))) :
    Carry.Ops (size k m) :=
  Carry.wires a Ring.R :: Carry.wires a Ring.after :: (w.map Borrow.Gate.act ++ [Carry.enc a])

theorem length (a : Carry.Assign k m) (w : Borrow.Word (Fin (size k m))) :
    (schedule a w).length = w.length + 3 := by
  simp only [schedule,List.length_cons,List.length_append,List.length_map,List.length_nil]

theorem first_ring (a : Carry.Assign k m) (w : Borrow.Word (Fin (size k m))) (s : Nat) :
    Carry.indexed s (schedule a w) (address (Nat.two_pow_pos s) 0) = Carry.wires a Ring.R := by
  simp only [Carry.indexed,address,Nat.zero_mod,schedule,List.getElem?_cons_zero,Option.getD_some]

/-- The physical correction/carry word has no other operations. Each
letter explicitly names its finite data wire(s) and has distinct pins.
The before/after macros and routing of named gates are not expanded. -/
theorem positioned_base (a : Carry.Assign k m) (h : ∃ q : Nat, m = q+q)
    (hn : 7 ≤ size k m) (s : Nat) (hs : 2496 * Carry.carryBudget k m + 3 ≤ 2^s) :
    ∃ w : Borrow.Word (Fin (size k m)),
      w.length ≤ 2496 * Carry.carryBudget k m ∧ (∀ g ∈ w, g.Valid) ∧
      let P := Carry.indexed s (schedule a w)
      P (address (Nat.two_pow_pos s) 0) = Carry.wires a Ring.R ∧
      (∀ x, eval P x = Carry.enc a (increment _ (Carry.dec a x))) ∧ Tower P := by
  obtain ⟨w,hw,hv,he⟩ := complete k m hn
  have fit : (schedule a w).length ≤ 2^s := by rw [length]; omega
  have correct (x) : eval (Carry.indexed s (schedule a w)) x =
      Carry.enc a (increment _ (Carry.dec a x)) := by
    rw [Carry.eval_indexed s _ fit,schedule,Carry.runOps,Carry.runOps,
      Carry.runOps_append,run_gates]
    have hmap : ∀ y, Borrow.run w y = Carry.complete k m y := he
    rw [hmap]
    exact Carry.rotated a h x
  exact ⟨w,hw,hv,first_ring a w s,correct,Tower.base _ _ _
    (Carry.dec_enc a) (Carry.enc_dec a) correct⟩

theorem fit (p r s : Nat) (hr : r < 10*3^p)
    (hc : 10*3^p < 16*(2*3^p/3-64)) (hs : 16*p ≤ s) :
    2496 * Carry.carryBudget (64+r) (3^p-1) + 3 ≤ 2^s := by
  have hp : 3 ≤ p := by
    by_cases h : 3 ≤ p
    · exact h
    have e : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases e with h|h|h <;> rw [h] at hc <;> simp at hc
  have hl := Carry.carry_budget_bound p r hr hc
  have hpow : 2^(12+(14+6*p)) ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add 2 12,show 2^12 = (4096:Nat) by decide] at hpow
  omega

theorem all_dimensions_base (p r s : Nat) (hr : r < 10*3^p)
    (hc : 10*3^p < 16*(2*3^p/3-64)) (hs : 16*p ≤ s) :
    size (64+r) (3^p-1) = 2*3^p+64+r ∧
    ∃ w : Borrow.Word (Fin (size (64+r) (3^p-1))),
      w.length ≤ 2496 * Carry.carryBudget (64+r) (3^p-1) ∧ (∀ g ∈ w, g.Valid) ∧
      let a := Carry.baseAssign p r hr hc
      let P := Carry.indexed s (schedule a w)
      P (address (Nat.two_pow_pos s) 0) = Carry.wires a Ring.R ∧
      (∀ x, eval P x = Carry.enc a (increment _ (Carry.dec a x))) ∧ Tower P := by
  obtain ⟨q,hq⟩ := Ring.odd_power p
  have hn : 7 ≤ size (64+r) (3^p-1) := by unfold size Carry.rest; omega
  exact ⟨by unfold size Carry.rest; omega,
    positioned_base (Carry.baseAssign p r hr hc) ⟨q,by omega⟩ hn s (fit p r s hr hc hs)⟩

#print axioms rename_valid
#print axioms read_run
#print axioms off_run
#print axioms Selector.unary
#print axioms Selector.pad
#print axioms Selector.fresh_dirty
#print axioms Selector.pin_inj
#print axioms Selector.snapshot
#print axioms Layout.place
#print axioms Triple.selector
#print axioms Triple.place
#print axioms Quad.selector
#print axioms Quad.place
#print axioms place_leaf
#print axioms place_word
#print axioms complete
#print axioms positioned_base
#print axioms fit
#print axioms all_dimensions_base
end ReturnFocus.CarryLeaf
