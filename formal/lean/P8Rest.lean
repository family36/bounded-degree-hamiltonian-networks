import P8Core

/-!
When the tape and cells stay in place, a heavy instruction needs
no routes or triples at any cell. Missing slots and port sources of a
bulk mask make no demand on the two states.
-/
namespace ReturnFocus.P8Dense
open ClockCycle Bridge Locality P7Local P8Core

variable {p k r : Nat}

theorem rest (t : Taps p k) (β : Dye) (a : Cell p) (b : Bool)
    (c : Option Port) (op : Heavy) (x y : Data p k r)
    (hn : usesS (.heavy c op) = false)
    (hg : ∀ h, c = some h → x (.y h) = y (.y h))
    (hi : x (.cell a b) = y (.cell a b))
    (hm : ∀ j u, source t (.cell a b) (.mask j) = .tape u → x (.tape u) = y (.tape u)) :
    action t β (.heavy c op) x (.cell a b) = action t β (.heavy c op) y (.cell a b) := by
  cases op with
  | tapeMirror _ => exact hi
  | rom =>
    cases b with
    | false => exact P7Mask.guarded_eq _ c x y hg hi (congrArg (· ^^ β a.val) hi)
    | true => exact hi
  | bulk =>
    cases b with
    | false =>
      have hb := P7Mask.bulk_eq (edge t r a) x y hm
      exact P7Mask.guarded_eq _ c x y hg hi (congr (congrArg Bool.xor hi) hb)
    | true => exact hi
  | _ => simp [usesS] at hn

#check rest
#print axioms rest
end ReturnFocus.P8Dense
