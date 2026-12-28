import U11Core
import U11Growth

/-!
Deterministic walks have a unique midpoint for each input. The cost
counts all midpoint tests, and one extra letter for the negative sign.
The exponent conversion is done only at the exit of the walk.
-/
namespace ReturnFocus.U11Formula
open Formula (Bits)
open D300Formula (walk walk_add)
variable {n h t q L : Nat}

/-- At most eight midpoint states. The two letters of slack cover
    the single final complement, with no rounding per level. -/
theorem scan_step (hq : q ≤ 8) (h t : Nat) :
    q * (4 * (4*4^h*32^t - 2)) + 1 ≤ 4*4^h*32^(t+1) - 2 := by
  have hp : 0 < 4*4^h*32^t :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hb := Nat.mul_le_mul_right (4 * (4*4^h*32^t - 2)) hq
  rw [Nat.pow_succ,← Nat.mul_assoc (4*4^h) (32^t) 32]
  omega

theorem scan_exit (h t : Nat) :
    (4*4^h*32^t - 2) + 2 ≤ 4*4^(h+g t) := by
  have hp : 2 ≤ 4*4^h*32^t := by
    rw [Nat.mul_assoc]
    have : 0 < 4^h*32^t := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  have hb : 32^t ≤ 4^(g t) := by
    change (2^5)^t ≤ (2^2)^(g t)
    rw [← Nat.pow_mul,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (scan_le t)
  rw [Nat.sub_add_cancel hp,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hb

/-- Split each interval into two possibly unequal halves. No padding or
    hypothesis on positions outside the supplied range is required. -/
theorem Cost.scan (step : Nat → Bits n → Fin q → Fin q) (hq : q ≤ 8)
    (he : ∀ j, j < L → ∀ u v, Reads h (fun x => step j x u = v))
    {j l : Nat} (hl : l ≤ 2^t) (hend : j+l ≤ L) (u v : Fin q) :
    Cost (4*4^h*32^t - 2) (fun x => walk step x j l u = v) := by
  induction t generalizing j l u v with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    cases l with
    | zero => exact (Reads.constant (h:=h) (u = v)).cost
    | succ l =>
      have : l = 0 := by simp at hl; omega
      subst l
      exact (he j (by omega) u v).cost
  | succ t ih =>
    let a := l / 2
    let c := l - a
    have hs : l = a+c := by omega
    rw [Nat.pow_succ] at hl
    let F (w : Fin q) (x : Bits n) := walk step x j a u = w
    let G (w : Fin q) (x : Bits n) := walk step x (j+a) c w = v
    have hf (w) : Cost (4*4^h*32^t - 2) (F w) :=
      ih (j:=j) (l:=a) (by omega) (by omega) u w
    have hg (w) : Cost (4*4^h*32^t - 2) (G w) :=
      ih (j:=j+a) (l:=c) (by omega) (by omega) w v
    have hu : ∀ x i k, F i x → F k x → i = k :=
      fun _ _ _ hi hk => Eq.trans (Eq.symm hi) hk
    apply ((Cost.exclusive hf hg hu).raise (scan_step hq h t)).congr
    intro x
    rw [hs,walk_add]
    unfold F G
    exact ⟨fun ⟨w,hw,hv⟩ => by rw [hw]; exact hv,fun h' => ⟨_,rfl,h'⟩⟩

theorem Reads.scan (step : Nat → Bits n → Fin q → Fin q) (hq : q ≤ 8)
    (he : ∀ j, j < L → ∀ u v, Reads h (fun x => step j x u = v))
    {j l : Nat} (hl : l ≤ 2^t) (hend : j+l ≤ L) (u v : Fin q) :
    Reads (h+g t) (fun x => walk step x j l u = v) := by
  have hg := two_le t
  exact (Cost.scan step hq he hl hend u v).reads (by omega) (scan_exit h t)

theorem Reads.scan4 (hq : q ≤ 8) (ht : L ≤ 2^t)
    (f : Nat → Fin 4 → Bits n → Bool)
    (hf : ∀ j, j < L → ∀ i, Reads 0 (fun x => f j i x = true))
    (δ : Nat → Bits 4 → Fin q → Fin q) (u v : Fin q) :
    Reads (6+g t) (fun x =>
      walk (fun j y => δ j (fun i => f j i y)) x 0 L u = v) := by
  apply Reads.scan (L:=L) _ hq _ ht (by omega)
  intro j hj a b
  exact Reads.table4 (f j) (hf j hj) (fun y => δ j y a = b)

#check scan_step
#print axioms scan_step
#check scan_exit
#print axioms scan_exit
#check Cost.scan
#print axioms Cost.scan
#check Reads.scan
#print axioms Reads.scan
#check Reads.scan4
#print axioms Reads.scan4
end ReturnFocus.U11Formula
