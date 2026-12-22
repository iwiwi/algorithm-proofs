module
public import Reach.BayRoute

@[expose] public section

/-! One dictionary toggle per traversed edge. Only bits are stored, and the names come from the sheet. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Sheet} {D : I → Lookup} {P : I → Pair} {t : I → Row}
  {A B : I → Wave.Arcs} {v w : I → List Nat} {n m x y : I → Nat}

abbrev Bits := Tree Bool
def value (T : Bits) (x : Nat) := (T.get x).getD false
def toggle (T : Bits) (x : Nat) := T.set x (some (!value T x))
def pulses (L : List Nat) := L.foldl toggle .tip

theorem toggle_get (L : List Nat) (x : Nat) : value (pulses L) x = parityAt L x := by
  induction L using Word.backInd with
  | nil => simp [value,pulses,Tree.tip_get,parityAt,Words.parity]
  | append_singleton L y ih =>
    change value ((L ++ [y]).foldl toggle .tip) x = _
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,parityAt,Words.append]
    change value (toggle (pulses L) y) x = (parityAt L x ^^ _)
    rw [← ih,toggle,value,Tree.get_set]
    by_cases e : y = x
    · subst y; simp [Words.parity,unit]
    simp [e,Words.parity,unit,value]

variable {T : I → Bits}

theorem fast_value (q : Quick Γ T) (r : Quick Γ x) : Quick Γ (fun i => value (T i) (x i)) :=
  (q.get r).getD (flag _ false)

theorem bit_ok {B : Nat} (l : 1 < B) (u : Bool) : valid B (put u) := by
  cases u
  · exact Nat.lt_trans (show 0 < 1 by decide) l
  · exact l

theorem make_pulses (q : Quick Γ v) :
    Makes Γ (fun i => pulses (v i)) (fun i => (v i).length) := by
  apply q.foldCopy (F:=toggle) (leaf _)
  · intro B l y z h _
    exact Tree.valid_set (v:=some (!value y z)) l h ⟨l,bit_ok l _⟩ _
  intro J Δ t x h w
  exact h.set w (fast_value h w).neg.some

end Reach.Bay
