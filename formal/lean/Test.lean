import Decoder

namespace ReturnFocus.ScanKit
open ClockCycle
open ReturnFocus Decoder
variable {n m R T L : Nat} {X : Type}

/-- Test means that a fixed schedule of L or fewer reads suffices.
    R counts only work bits; the program counter is charged separately. -/
def Test (R L : Nat) (f : State n → Bool) : Prop :=
  ∃ A : Decoder.Scan n (State R), A.tape.length ≤ L ∧ ∀ x, Decoder.answer A x = f x

def rebuild (c : Codec X R) (A : Scan n X) : Scan n (State R) where
  init := c.enc A.init
  tape := A.tape.map (fun h => ⟨h.pos,fun b u => c.enc (h.upd (c.dec b) u)⟩)
  out := fun b => A.out (c.dec b)

theorem of_scan (c : Codec X R) (A : Scan n X)
    (hL : A.tape.length ≤ L) {f : State n → Bool} (hf : ∀ x, answer A x = f x) :
    Test R L f := by
  refine ⟨rebuild c A, by simpa [rebuild], ?_⟩
  intro x
  have hx (tape : List (ReadBit n X)) (z : X) :
      Decoder.run x (tape.map (fun h => (⟨h.pos,fun b u =>
        c.enc (h.upd (c.dec b) u)⟩ : ReadBit n (State R)))) (c.enc z) =
      c.enc (Decoder.run x tape z) := by
    induction tape generalizing z with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons,Decoder.run,c.left,ih]
  simp only [rebuild,answer,hx,c.left]
  exact hf x

def codec (r : Nat) : Codec (State r) r := ⟨id,id,fun _ => rfl⟩

theorem compose (d : Fin n) (c : Codec X T) (A : Scan m X)
    {v : Fin m → State n → Bool} (hv : ∀ j, Test R L (v j))
    {f : State n → Bool} (hf : ∀ x, answer A (fun j => v j x) = f x) :
    Test (T+R) (A.tape.length*(L+2)) f := by
  let B := fun j => Classical.choose (hv j)
  have hb (j) : (B j).tape.length ≤ L := (Classical.choose_spec (hv j)).1
  have he (j) (x) : answer (B j) x = v j x := (Classical.choose_spec (hv j)).2 _
  apply of_scan (product c (codec R)) (substitute d A B (fun _ => false))
    (substitute_length _ _ _ _ _ hb)
  intro x
  rw [substitute_ok]
  simpa only [he] using hf x

variable {f g : State n → Bool} {U V : Nat}

theorem Test.monotone (h : Test R L f) (hr : R ≤ U) (hl : L ≤ V) : Test U V f := by
  obtain ⟨A,ha,he⟩ := h
  let c : Codec (State R) U :=
    ⟨fun x i => if h : i.val < R then x ⟨i.val,h⟩ else false,
     fun y j => y (j.castLE hr),by intro x; funext j; simp [j.isLt]⟩
  exact of_scan c A (Nat.le_trans ha hl) he

theorem Test.binary (hf : Test R L f) (hg : Test U V g) (op : Bool → Bool → Bool) :
    Test (R+U) (L+V) (fun x => op (f x) (g x)) := by
  obtain ⟨A,ha,he⟩ := hf
  obtain ⟨B,hb,hd⟩ := hg
  refine of_scan (product (codec R) (codec U)) (combine op A B) ?_ ?_
  · rw [combine_length]; exact Nat.add_le_add ha hb
  · intro x; rw [combine_ok,he,hd]

theorem Test.not (hf : Test R L f) : Test R L (fun x => !(f x)) := by
  obtain ⟨A,ha,he⟩ := hf
  exact ⟨negate A,ha,fun x => by rw [negate_ok,he]⟩

theorem constant (b : Bool) : Test R L (fun _ : State n => b) :=
  ⟨⟨fun _ => false,[],fun _ => b⟩,Nat.zero_le _,fun _ => rfl⟩

theorem read (i : Fin n) : Test 1 1 (fun x => x i) :=
  ⟨⟨fun _ => false,[⟨i,fun _ b _ => b⟩],fun x => x 0⟩,Nat.le_refl _,fun _ => rfl⟩

#print axioms Test.monotone
#print axioms Test.binary
#print axioms of_scan
#print axioms compose
end ReturnFocus.ScanKit
