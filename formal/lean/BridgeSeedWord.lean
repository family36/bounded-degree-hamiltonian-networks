import FinalClock

/- The physical seed of Pitch, with an arbitrary edge assignment. The
   interpreter may change its exceptional ring instruction only. -/
namespace ReturnFocus.BridgeSeed
open ClockCycle
open Locality Bridge Assembler Invariant SeedLower
open ShearIndex (Assign)
open scoped Classical
variable {p r h s : Nat}

def aligned (a : Assign p r) (h : Nat) :=
  SeedIndex.align Op.nop ((Pitch.span p-(3^p-1))*Pitch.height p h) (ShearIndex.job a h)

def stream (a : Assign p r) (h : Nat) :=
  SeedIndex.expanded Op.ring Op.nop h (Pitch.span p) (Pitch.height p h)
    (ShearIndex.job a h) (SeedV.v p r)

theorem original (hr : r < 10*3^p) (hc : 10*3^p < 16*(2*3^p/3-64)) (h : Nat) :
    stream (Carry.baseAssign p r hr hc) h = Pitch.stream hr hc h := rfl

theorem expand_stream (a : Assign p r) (h : Nat) :
    (Assembler.base (Pitch.leaves p r h)).flatMap (emit (aligned a h) (SeedV.v p r)) =
      stream a h := by
  simp only [Assembler.base,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.flatMap_map,emit,List.append_nil,List.singleton_append,
    stream,SeedIndex.expanded,aligned,Pitch.leaves]

def Compatible (a : Assign p r) (act : Act Op (Route.n p r)) : Prop :=
  (∀ β g, g ≠ Op.ring → act β g = hardware p r β g) ∧
  ∀ β x, act β .ring (Route.π p r x) = Route.π p r (Carry.wires a Ring.R x)

theorem run_same {a : Assign p r} {act : Act Op (Route.n p r)} (ha : Compatible a act)
    (β : Dye) (l : List Op) (hl : ∀ g ∈ l, Ordinary g) :
    Assembler.run act β l = Assembler.run (hardware p r) β l := by
  have hm : l.map (act β) = l.map (hardware p r β) := by
    apply List.map_congr_left
    intro g hg
    exact ha.1 β g (hl g hg).1
  rw [Assembler.run,Assembler.run,hm]

theorem aligned_run {a : Assign p r} {act : Act Op (Route.n p r)} (ha : Compatible a act)
    (hh : Route.n p r ≤ 2^h) (β : Dye) (j : Job p) (x : State (Route.n p r)) :
    Assembler.run act β (aligned a h j) (Route.π p r x) =
      Route.π p r (BeforeAfter.emit a j x) := by
  obtain ⟨d,_,hd⟩ := Pitch.pad_form ((Pitch.span p-(3^p-1))*Pitch.height p h)
    (ShearIndex.job a h) j
  change aligned a h j = _ at hd
  have ho : ∀ g ∈ aligned a h j, Ordinary g := by
    rw [hd]
    intro g hg
    exact (List.mem_append.mp hg).elim (ShearIndex.job_ord a h j g) (PaddedLeaf.idle_ord d g)
  rw [run_same ha β _ ho,hd,Assembler.run_append,PaddedLeaf.idle_run]
  exact ShearIndex.job_ok a hh j β x

theorem jobs_run {a : Assign p r} {act : Act Op (Route.n p r)} (ha : Compatible a act)
    (hh : Route.n p r ≤ 2^h) (β : Dye) (w : List (Job p)) (x : State (Route.n p r)) :
    Assembler.run act β (w.flatMap (aligned a h)) (Route.π p r x) =
      Route.π p r (BeforeAfter.physical a w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    rw [List.flatMap_cons,Assembler.run_append,aligned_run ha hh]
    exact ih _

theorem macro_run {a : Assign p r} {act : Act Op (Route.n p r)} (ha : Compatible a act)
    (hh : Route.n p r ≤ 2^h) (β : Dye) (g : Node p r) (x : State (Route.n p r)) :
    Assembler.run act β (emit (aligned a h) (SeedV.v p r) g) (Route.π p r x) =
      Route.π p r (g.eval a x) := by
  obtain ⟨h1,h2⟩ := BeforeAfter.power_wires p a
  cases g with
  | ring => exact ha.2 β x
  | leaf l =>
    rw [emit,SeedV.v,run_same ha β _ (PaddedLeaf.render_ord _ _ _),SeedV.raw,
      PaddedLeaf.render_ok p r _ (SeedLeaf.word_valid (SeedV.enough p r) l),SeedLeaf.word_ok]
    rfl
  | after => rw [emit,jobs_run ha hh,h2]; rfl
  | before => rw [emit,jobs_run ha hh,h1]; rfl

theorem cycle {a : Assign p r} {act : Act Op (Route.n p r)} (ha : Compatible a act)
    (hh : Route.n p r ≤ 2^h)
    (h1 : (Pitch.leaves p r h).length + 3 ≤ 2^s)
    (h2 : (stream a h).length ≤ 2^s) (β : Dye) :
    Full (net (interp (make s act .nop (stream a h)) β)) (2^(s+Route.n p r)) := by
  let w := Pitch.leaves p r h
  have fit : (Carry.schedule a w).length ≤ 2^s := by rw [Carry.schedule_length]; exact h1
  have hm (x) : eval (Carry.indexed s (Carry.schedule a w)) x =
      Carry.enc a (increment _ (Carry.dec a x)) := by
    rw [Carry.eval_indexed _ _ fit,Carry.schedule,Carry.runOps,Carry.runOps,
      Carry.runOps_append,Carry.runOps_leaf,SeedIndex.word_ok hh]
    obtain ⟨q,hq⟩ := Ring.odd_power p
    exact Carry.rotated a ⟨q,by omega⟩ x
  have hi (β : Dye) : act β .nop = id :=
    (ha.1 β _ (by intro e; cases e)).trans (PhysicalRing.nop _ _ _)
  rw [← expand_stream] at h2 ⊢
  obtain ⟨e,d,hde,hed,he⟩ := assemble_seed a w act .nop (emit (aligned a h) (SeedV.v p r))
    (Route.π p r) (Route.ρ p r) (Route.ρπ p r) (Route.πρ p r)
    fit h2 hi hm (fun β g _ => macro_run ha hh β g)
  exact net_full _ (Tower.base _ e d hde hed (he β)).good

#check cycle
#print axioms original
#print axioms cycle
end ReturnFocus.BridgeSeed

