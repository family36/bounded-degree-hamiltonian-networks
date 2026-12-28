import BridgeSeedMask

/- The support for each row is fixed before the address is chosen.
   In the low range it includes both the published machine's 99 slots
   and the 20 inputs of the new simultaneous instruction. -/
namespace ReturnFocus.BridgeSeed
open ClockCycle Locality Bridge Assembler SeedLower
open scoped Classical
variable {p r s H P : Nat}

theorem combined (p r s : Nat) (l : List Op) (β : Dye) :
    Degree (net (interp (make s (machineAct p r) .nop l) β)) (s+119) := by
  let b := Route.n p r
  let L := machine (Route.sz p r) (Hooks p) (fun g : Op => g)
  let clock := (List.finRange s).map (Fin.castAdd b)
  have len : clock.length = s := by simp [clock]
  have clockEq (x y : State (s+b)) (h : ∀ i ∈ clock, x i = y i) :
      (unpack (s:=s) (b:=b) x).1 = (unpack (s:=s) (b:=b) y).1 := by
    apply congrArg num
    funext i
    exact h _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
  intro j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨clock, by omega, ?_⟩
    intro x y hxy
    simp only [net,pack,step,Fin.addCases_left,clockEq x y hxy]
  | right j =>
    let use := fun u => (L.wire j u).natAdd s
    obtain ⟨w,hw,hd⟩ := pulse_degree p r j
    refine ⟨clock ++ (slots.map use ++ w.map (Fin.natAdd s)), ?_, ?_⟩
    · rw [List.length_append,List.length_append,len,List.length_map,num_slots,List.length_map]
      omega
    intro x y hxy
    have hc := clockEq x y (fun i hi => hxy _ (List.mem_append.mpr (.inl hi)))
    have ordinaryEq : (unpack (s:=s) (b:=b) x).2 ∘ L.wire j =
        (unpack (s:=s) (b:=b) y).2 ∘ L.wire j :=
      funext fun t => hxy (use t) (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨t,all_slots t,rfl⟩)))))
    have specialEq := hd (unpack (s:=s) (b:=b) x).2 (unpack (s:=s) (b:=b) y).2
      (fun i hi => hxy _ (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨i,hi,rfl⟩))))))
    have eq (g : Op) :
        machineAct p r β g (unpack (s:=s) (b:=b) x).2 j =
        machineAct p r β g (unpack (s:=s) (b:=b) y).2 j := by
      unfold machineAct
      split
      · exact specialEq
      · exact congrArg (L.code β g j).run ordinaryEq
    simp only [net,pack,step,Fin.addCases_right,interp,make,hc]
    exact eq _

theorem low (cap : Fits P H s) (hs : s ≤ 181) (hp : 4 ≤ p) (hu : p ≤ P)
    (hr : r < 10*3^p) : Target.Realizable (s+(2*3^p+64+r)) 300 := by
  have hc : 64+r ≤ 16*3^p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hp
    omega
  obtain ⟨h,hh,hh',_⟩ := SeedIndex.regular (64+r) (3^p-1)
  obtain ⟨h1,h2⟩ := fit cap (by omega) hu hr hh' (grouped hc)
  let β : Dye := fun _ => false
  have hf := cycle (compatible hc) hh h1 h2 β
  rw [← Reduction.width_eq p r]
  exact realize hf (combined _ _ _ _ _) (by omega)

theorem low_interval (n : Nat) (cap : Fits P H s) (hs : s ≤ 181) (hp : 4 ≤ p)
    (hu : p ≤ P) (lo : s+(2*3^p+64) ≤ n) (hi : n < s+(12*3^p+64)) :
    Target.Realizable n 300 := by
  let r := n-(s+(2*3^p+64))
  have he : n = s+(2*3^p+64+r) := by unfold r; omega
  rw [he]
  exact low cap hs hp hu (by unfold r; omega)

theorem start (n : Nat) (hi : n ≤ 300) : Target.Realizable n 300 := by
  refine realize (increment_full n) (d:=n) ?_ hi
  intro i
  refine ⟨List.finRange n, by simp, ?_⟩
  intro x y h
  have e : x = y := funext fun j => h j (List.mem_finRange j)
  rw [e]

theorem small (n : Nat) (hi : n < 12*3^19) : Target.Realizable n 300 := by
  by_cases h : n ≤ 300
  · exact start n h
  by_cases h4 : n < 75+(12*3^4+64)
  · exact low_interval n fits4 (by decide) (p:=4) (by decide) (by decide) (by omega) h4
  by_cases h5 : n < 100+(12*3^5+64)
  · exact low_interval n fits7 (by decide) (p:=5) (by decide) (by decide) (by omega) h5
  by_cases h6 : n < 100+(12*3^6+64)
  · exact low_interval n fits7 (by decide) (p:=6) (by decide) (by decide) (by omega) h6
  exact published_range n (by omega) hi

#check combined
#check small
#print axioms combined
#print axioms low
#print axioms small
end ReturnFocus.BridgeSeed

