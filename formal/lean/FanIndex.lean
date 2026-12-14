import ShearBase
import ShearIndex

/- Uniform random access to the fan, descending sweep, and padded cut rows.
   A separately proved decoder for one addressed Job is parameterized
   explicitly by the required work exponent. -/
namespace ReturnFocus.FanIndex
open ClockCycle ScanKit BeforeAfter ShearScan
open Locality (Op)
variable {m n p h r B C D : Nat}

private theorem shear_eq {a b : Shear m}
    (hd : a.dst.val = b.dst.val) (hs : a.src.val = b.src.val)
    (hb : a.sign = b.sign) : a = b := by
  cases a; cases b
  simp only at hd hs hb
  cases Fin.ext hd
  cases Fin.ext hs
  cases hb
  rfl

def fanAt (b : Bool) (i : Fin m) : Shear m :=
  ⟨Fin.last m, i.castSucc, Fin.ne_of_val_ne (by
     simp only [Fin.val_last,Fin.val_castSucc]; omega),
    b ^^ BinaryScan.bit i.val 0⟩

def backAt (i : Fin m) : Shear m :=
  ⟨⟨m-i.val-1,by omega⟩,⟨m-i.val,by omega⟩,
    Fin.ne_of_val_ne (by dsimp; omega),false⟩

private theorem step_sign (i : Nat) (b : Bool) :
    ((!b) ^^ BinaryScan.bit i 0) = (b ^^ BinaryScan.bit (i+1) 0) := by
  have e : BinaryScan.bit (i+1) 0 = !BinaryScan.bit i 0 := by
    apply Bool.eq_iff_iff.mpr
    simp [BinaryScan.bit]
    omega
  rw [e]
  cases b <;> cases BinaryScan.bit i 0 <;> rfl

theorem fan_get (b : Bool) (i : Fin m) :
    (fan m b)[i.val]? = some (fanAt b i) := by
  induction m generalizing b with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      rw [fan,Fin.val_zero,List.getElem?_cons_zero]
      apply congrArg some
      apply shear_eq <;> simp [fanEdge,fanAt,BinaryScan.bit]
    | succ j =>
      rw [fan,Fin.val_succ,List.getElem?_cons_succ,up,List.getElem?_map,ih]
      apply congrArg some
      apply shear_eq
      · rfl
      · rfl
      · exact step_sign _ _

theorem back_get (i : Fin m) :
    (back m)[i.val]? = some (backAt i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [back]
    by_cases hj : i.val < m
    · rw [List.getElem?_append_left (by rw [up_length,back_length]; exact hj),
        up,List.getElem?_map,ih ⟨i.val,hj⟩]
      apply congrArg some
      apply shear_eq <;> simp only [Shear.map,backAt,Fin.val_succ] <;> omega
    · have he : i.val = m := by omega
      rw [List.getElem?_append_right (by rw [up_length,back_length]; omega),
        up_length,back_length, he, Nat.sub_self,List.getElem?_cons_zero]
      apply congrArg some
      apply shear_eq <;> simp only [headEdge,backAt,Fin.val_succ,Fin.val_zero] <;> omega

theorem rewind_get (c : Site m) (i : Fin m) :
    (rewind c)[i.val]? =
      some (Shear.map (rot c) (rot_inj c) (backAt i)) := by
  rw [rewind,List.getElem?_map,back_get]
  rfl

/- Keep every auxiliary Job well-typed, even at padding addresses:
   use min(a,m-1) internally and check the interval separately. -/

def capF (hm : 0 < m) (a : Nat) : Fin m :=
  ⟨m-1-(m-1-a),by omega⟩

theorem capF_get (hm : 0 < m) (a : Nat) (ha : a < m) : (capF hm a).val = a := by
  simp only [capF]; omega

def Room (m n : Nat) := 2*(m+1) < 2^n

theorem Room.one (r : Room m n) : 1 < 2^n := by unfold Room at r; omega

def Room.pin (r : Room m n) : Fin n :=
  ⟨0,by
    have ho := r.one
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl _) ho)
    | succ n => omega⟩

theorem Room.left (r : Room m n) : m+1 < 2^n := by unfold Room at r; omega

theorem Room.site (r : Room m n) (c : State n → Site m) :
    SmallNat (fun z => (c z).val) :=
  fun z => Nat.lt_trans (c z).isLt r.left

theorem Room.cap {t : Nat} (r : Room m n) (ht : 0 < t) (hm : t ≤ m+1)
    {x : State n → Nat} (hx : Field B x) (hs : SmallNat x) :
    Field (B+12) (fun z => (capF ht (x z)).val) := by
  have f : Field B (fun _ : State n => t-1) := Field.const _
  have s : SmallNat (fun _ : State n => t-1) :=
    fun _ => Nat.lt_of_le_of_lt (by dsimp; omega) r.left
  have a := f.sub hx r.pin s hs
  exact (f.sub a r.pin s (s.sub x)).raise (by omega)

theorem Room.back_fields (r : Room m n) {i : State n → Fin m}
    (hi : Field B (fun z => (i z).val)) :
    Field (B+6) (fun z => (backAt (i z)).dst.val) ∧
    Field (B+6) (fun z => (backAt (i z)).src.val) := by
  have s (a : Nat) (ha : a ≤ m) : SmallNat (fun _ : State n => a) :=
    fun _ => Nat.lt_of_le_of_lt (by dsimp; omega) r.left
  have f (a : Nat) (ha : a ≤ m) : Field (B+6) (fun z => a-(i z).val) :=
    ((Field.const (B:=B) a).sub hi r.pin (s a ha)
      (fun z => Nat.lt_trans (i z).isLt (s m (Nat.le_refl _) z))).raise (by omega)
  exact ⟨(f (m-1) (by omega)).congr (fun z => by simp only [backAt]; omega),
    f m (Nat.le_refl _)⟩

private theorem wrap (a M : Nat) (h : a < 2*M) :
    (if a < M then a else a-M) = a%M := by
  split
  next ha => rw [Nat.mod_eq_of_lt ha]
  next ha => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : a-M < M)]

theorem Room.rotate (r : Room m n) {c i : State n → Site m}
    (hc : Field B (fun z => (c z).val)) (hi : Field B (fun z => (i z).val)) :
    Field (4*B+70) (fun z => (rot (c z) (i z)).val) := by
  have h1 : SmallNat (fun _ : State n => 1) := fun _ => r.one
  have hm : SmallNat (fun _ : State n => m+1) := fun _ => r.left
  have hc' := hc.add (Field.const (B:=B) 1) r.pin (r.site c) h1
  have sc' : SmallNat (fun z => (c z).val+1) :=
    fun z => Nat.lt_of_le_of_lt (c z).isLt r.left
  let a (z : State n) := (i z).val + ((c z).val+1)
  have fa : Field (B+12) a := (hi.add hc' r.pin (r.site i) sc').raise (by omega)
  have bound (z : State n) : a z < 2*(m+1) := by
    unfold a
    have e := (i z).isLt
    have f := (c z).isLt
    omega
  have sa : SmallNat a := fun z => Nat.lt_trans (bound z) r
  have fm : Field B (fun _ : State n => m+1) := Field.const _
  have choose := fa.lt fm r.pin sa hm
  have cut := fa.sub fm r.pin sa hm
  refine ((Field.mux choose fa cut).raise (C:=4*B+70) (by omega)).congr ?_
  intro z
  simp only [decide_eq_true_eq]
  exact wrap _ _ (bound z)

def input (B : Nat) := 4*(B+18)+70

def cost (B C : Nat) := 4*B+C+32

def Given (n D C : Nat) (g : SeedIndex.Job m → List Op) : Prop :=
  ∀ (j : State n → SeedIndex.Job m) (i : State n → Nat),
    Easy D j → Field D i → SmallNat i → ∀ t : Op → Bool,
    Cheap C (fun z => t (((g (j z))[i z]?).getD .nop))

def frontJob (i : Fin m) : SeedIndex.Job m := (.opened,fanAt false i)

def backJob (i : Fin m) : SeedIndex.Job m := (.opened,backAt i)

def cutJob (c : Site m) (i : Fin m) : SeedIndex.Job m :=
  (.first c,Shear.map (rot c) (rot_inj c) (backAt i))

theorem front_easy {i : State n → Fin m}
    (hi : Field (B+12) (fun z => (i z).val)) :
    Easy (input B) (fun z => frontJob (i z)) := by
  have h := hi.raise (C:=input B) (by unfold input; omega)
  refine ⟨fix _ _ true,Field.const (m+1),Field.const m,h,?_⟩
  exact (h 0).congr (fun z => by simp [frontJob,fanAt])

theorem back_easy (r : Room m n) {i : State n → Fin m}
    (hi : Field (B+12) (fun z => (i z).val)) :
    Easy (input B) (fun z => backJob (i z)) := by
  obtain ⟨hd,hs⟩ := r.back_fields hi
  exact ⟨fix _ _ true,Field.const (m+1),hd.raise (by unfold input; omega),
    hs.raise (by unfold input; omega),fix _ _ false⟩

theorem cut_easy (r : Room m n) {c : State n → Site m} {i : State n → Fin m}
    (hc : Field (B+12) (fun z => (c z).val)) (hi : Field (B+12) (fun z => (i z).val)) :
    Easy (input B) (fun z => cutJob (c z) (i z)) := by
  obtain ⟨hd,hs⟩ := r.back_fields hi
  have hc' := hc.raise (C:=B+18) (by omega)
  exact ⟨fix _ _ false,hc.raise (by unfold input; omega),
    r.rotate (i:=fun z => (backAt (i z)).dst) hc' hd,
    r.rotate (i:=fun z => (backAt (i z)).src) hc' hs,fix _ _ false⟩

theorem front_hit (i : Fin m) : (SeedIndex.front m)[i.val]? = some (frontJob i) := by
  rw [SeedIndex.front,guarded,List.getElem?_map,fan_get]
  rfl

theorem back_hit (i : Fin m) : (beforeCode m)[i.val]? = some (backJob i) := by
  rw [beforeCode,guarded,List.getElem?_map,back_get]
  rfl

theorem cut_hit (c : Site m) (i : Fin m) :
    (SeedIndex.line c)[i.val]? = some (cutJob c i) := by
  rw [SeedIndex.line,guarded,List.getElem?_map,rewind_get]
  rfl

/- A fixed-width array, with an independent linear bound on the number of jobs. -/

variable {x : State n → Nat} {g : SeedIndex.Job m → List Op} {U J : Nat}

private theorem select_lt {t : Nat} (r : Room m n) (ht : t ≤ m+1)
    (hx : Field B x) (hs : SmallNat x) {f : State n → Bool} (hf : Cheap C f)
    (b : Bool) : Cheap (2*B+C+15) (fun z => if x z < t then f z else b) := by
  have st : SmallNat (fun _ : State n => t) := fun _ => Nat.lt_of_le_of_lt ht r.left
  have h := hx.lt (Field.const (B:=B) t) r.pin hs st
  exact ((h.split hf (fix n 0 b)).raise (by omega)).congr (fun z => by simp)

theorem slot_form (hm : 0 < m) (U : Nat) (g : SeedIndex.Job m → List Op)
    (l : List (SeedIndex.Job m)) (hl : l.length = m) (j : Fin m → SeedIndex.Job m)
    (hit : ∀ i : Fin m, l[i.val]? = some (j i)) (a : Nat) (t : Op → Bool) :
    t ((SeedIndex.slot U l g a).getD .nop) =
      if a/U < m then t (((g (j (capF hm (a/U))))[a%U]?).getD .nop) else t .nop := by
  unfold SeedIndex.slot
  split
  next ha =>
    have e := hit (capF hm (a/U))
    rw [capF_get _ _ ha] at e
    rw [e]; rfl
  next ha =>
    rw [List.getElem?_eq_none (by omega)]; rfl

private theorem straight {q : Nat} (r : Room m n) (hm : 0 < m)
    (hU : U = 2^q) (hg : Given n (input B) C g)
    (l : State n → List (SeedIndex.Job m)) (hl : ∀ z, (l z).length = m)
    (j : State n → Fin m → SeedIndex.Job m)
    (hit : ∀ z (i : Fin m), (l z)[i.val]? = some (j z i))
    (easy : ∀ i : State n → Fin m, Field (B+12) (fun z => (i z).val) →
      Easy (input B) (fun z => j z (i z)))
    (hx : Field B x) (hs : SmallNat x) (t : Op → Bool) :
    Cheap (2*B+C+15) (fun z => t ((SeedIndex.slot U (l z) g (x z)).getD .nop)) := by
  subst U
  have hi := r.cap hm (by omega) (hx.shift q) (hs.shift q)
  have e := hg _ _ (easy _ hi) ((hx.clip q).raise (by unfold input; omega)) (hs.clip q) t
  have h := select_lt r (show m ≤ m+1 by omega) (hx.shift q) (hs.shift q) e (t .nop)
  exact h.congr (fun z => (slot_form hm _ _ (l z) (hl z) (j z) (hit z) _ t).symm)

theorem front_array {q : Nat} (r : Room m n) (hm : 0 < m)
    (hU : U = 2^q) (hg : Given n (input B) C g)
    (hx : Field B x) (hs : SmallNat x) (t : Op → Bool) :
    Cheap (cost B C) (fun z => t ((SeedIndex.slot U (SeedIndex.front m) g (x z)).getD .nop)) :=
  (straight r hm hU hg (fun _ => SeedIndex.front m)
    (fun _ => by rw [SeedIndex.front,guarded,List.length_map,fan_length])
    (fun _ => frontJob) (fun _ => front_hit) (fun _ => front_easy)
    hx hs t).raise (by unfold cost; omega)

theorem back_array {q : Nat} (r : Room m n) (hm : 0 < m)
    (hU : U = 2^q) (hg : Given n (input B) C g)
    (hx : Field B x) (hs : SmallNat x) (t : Op → Bool) :
    Cheap (cost B C) (fun z => t ((SeedIndex.slot U (beforeCode m) g (x z)).getD .nop)) :=
  (straight r hm hU hg (fun _ => beforeCode m) (fun _ => (lengths m).1)
    (fun _ => backJob) (fun _ => back_hit) (fun _ => back_easy r)
    hx hs t).raise (by unfold cost; omega)

theorem cut_form (hm : 0 < m) (hJ : m ≤ J)
    (hw : ∀ j, (g j).length = U) (hu : 0 < U) (a : Nat) (t : Op → Bool) :
    t ((SeedIndex.slot (J*U) (List.finRange (m+1)) (SeedIndex.row .nop J U g) a).getD .nop) =
      if a/(J*U) < m+1 then
        t ((SeedIndex.slot U (SeedIndex.line (capF (Nat.succ_pos _) (a/(J*U))))
          g (a%(J*U))).getD .nop)
      else t .nop := by
  have hp : 0 < J*U := Nat.mul_pos (by omega) hu
  unfold SeedIndex.slot
  split
  next ha =>
    let c : Site m := capF (Nat.succ_pos _) (a/(J*U))
    have he : (List.finRange (m+1))[a/(J*U)]? = some c := by
      rw [List.getElem?_eq_getElem (by simpa using ha), List.getElem_finRange]
      exact congrArg some (Fin.ext (capF_get _ _ ha).symm)
    rw [he,Option.bind_some,SeedIndex.row_read .nop _ hm hJ hw hu c _ (Nat.mod_lt _ hp)]
    split
    next hin => rfl
    next hout =>
      have e : (SeedIndex.line c).length ≤ a%(J*U)/U := by
        rw [SeedIndex.line,guarded,List.length_map,rewind_length]
        exact (Nat.le_div_iff_mul_le hu).mpr (by omega)
      rw [List.getElem?_eq_none e]; rfl
  next ha =>
    rw [List.getElem?_eq_none (by rw [List.length_finRange]; omega)]
    rfl

theorem cut_array {q w : Nat} (r : Room m n) (hm : 0 < m)
    (hJ : m ≤ J) (hw : ∀ j, (g j).length = U) (hU : U = 2^q) (hW : J*U = 2^w)
    (hg : Given n (input B) C g) (hx : Field B x) (hs : SmallNat x) (t : Op → Bool) :
    Cheap (cost B C) (fun z => t ((SeedIndex.slot (J*U) (List.finRange (m+1))
      (SeedIndex.row .nop J U g) (x z)).getD .nop)) := by
  let c (z : State n) : Site m := capF (Nat.succ_pos _) (x z/(J*U))
  have hq : Field B (fun z => x z/(J*U)) := by rw [hW]; exact hx.shift w
  have sq : SmallNat (fun z => x z/(J*U)) := by rw [hW]; exact hs.shift w
  have hc : Field (B+12) (fun z => (c z).val) := r.cap _ (Nat.le_refl _) hq sq
  have hr : Field B (fun z => x z%(J*U)) := by rw [hW]; exact hx.clip w
  have sr : SmallNat (fun z => x z%(J*U)) := by rw [hW]; exact hs.clip w
  have e := straight r hm hU hg (fun z => SeedIndex.line (c z))
    (fun _ => by rw [SeedIndex.line,guarded,List.length_map,rewind_length])
    (fun z => cutJob (c z)) (fun z => cut_hit (c z)) (fun _ => cut_easy r hc) hr sr t
  have h := select_lt r (Nat.le_refl _) hq sq e (t .nop)
  have hu : 0 < U := by rw [hU]; exact Nat.two_pow_pos _
  exact (h.raise (by unfold cost; omega)).congr
    (fun z => (cut_form hm hJ hw hu (x z) t).symm)

/- Specialization to the actual rectangular layout. The Job contract is
   uniform in the assignment; no hypothesis is made on a queried address. -/
open ShearIndex (job job_length jobWidth jobWidth_two)

theorem space (hp : 1 ≤ p) (hn : 32*p ≤ n) :
    Room (3^p-1) n ∧ 0 < 3^p-1 ∧ 3^p-1 ≤ 2^(2*p) := by
  have ht := SeedLower.ternary_bound p
  have h3 : 3^1 ≤ 3^p := Nat.pow_le_pow_right (by decide) hp
  have hn' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*p+2 ≤ n)
  rw [Nat.pow_add] at hn'
  unfold Room
  omega

variable {a : ShearIndex.Assign p r}

theorem front (hp : 1 ≤ p) (hn : 32*p ≤ n)
    (hg : Given n (input B) C (job a h))
    (hx : Field B x) (hs : SmallNat x) (t : Op → Bool) :
    Cheap (cost B C) (fun z => t ((SeedIndex.slot (jobWidth p h)
      (SeedIndex.front (3^p-1)) (job a h) (x z)).getD .nop)) := by
  obtain ⟨room,hm,_⟩ := space hp hn
  exact front_array room hm (jobWidth_two p h) hg hx hs t

theorem back (hp : 1 ≤ p) (hn : 32*p ≤ n)
    (hg : Given n (input B) C (job a h))
    (hx : Field B x) (hs : SmallNat x) (t : Op → Bool) :
    Cheap (cost B C) (fun z => t ((SeedIndex.slot (jobWidth p h)
      (beforeCode (3^p-1)) (job a h) (x z)).getD .nop)) := by
  obtain ⟨room,hm,_⟩ := space hp hn
  exact back_array room hm (jobWidth_two p h) hg hx hs t

theorem cut (hp : 1 ≤ p) (hr : r < 10*3^p) (hn : 32*p ≤ n)
    (hg : Given n (input B) C (job a h))
    (hx : Field B x) (hs : SmallNat x) (t : Op → Bool) :
    Cheap (cost B C) (fun z => t ((SeedIndex.slot (2^(2*p)*jobWidth p h)
      (List.finRange (3^p-1+1)) (SeedIndex.row .nop (2^(2*p))
        (jobWidth p h) (job a h)) (x z)).getD .nop)) := by
  obtain ⟨room,hm,hJ⟩ := space hp hn
  exact cut_array room hm hJ (job_length a h hr) (jobWidth_two p h)
    (show 2^(2*p) * jobWidth p h = 2^(2*p+(2*h+2*p+25)) by
      rw [jobWidth_two,← Nat.pow_add]) hg hx hs t

#print axioms fan_get
#print axioms back_get
#print axioms rewind_get
#print axioms Room.rotate
#print axioms slot_form
#print axioms cut_form
#print axioms front
#print axioms back
#print axioms cut

end ReturnFocus.FanIndex
