module
public import Reach.BayBridge

@[expose] public section

/-! Costed construction of the raw crossing signal, with a separate branch when there is no second occupied orbit. -/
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

theorem make_split (s : Quick Γ S) (e : ∀ i, Works (S i)) :
    Makes Γ (fun i => splitFace (S i)) (fun i => (S i).length) := by
  apply (make_borders s e).join
  intro J Δ π p t
  exact t.second.isEmpty.neg.cost _

theorem make_two (s : Quick Γ S) (l : bounded Γ.size (fun i => (S i).length))
    (e : ∀ i, Works (S i)) (r : ∀ i, Route (S i) (start (S i) false) (start (S i) true)) :
    Makes Γ (fun i => pulses (changes (S i) (start (S i) false) (start (S i) true)))
      (fun i => (S i).length) := by
  apply (make_rings s e).join
  intro J Δ π p t
  have w : Quick Δ (fun j => start (S (π j)) false) := t.first.headD (constant _ 0)
  have v : Quick Δ (fun j => start (S (π j)) true) := t.second.headD (constant _ 0)
  apply (make_changes (p.get s) w v (p.small l) (fun _ => r _)).join
  intro K Ω ρ q z
  exact (make_pulses z).relax (fun _ => Nat.le_trans (List.length_filterMap_le ..) (r _).length)

theorem make_raw (s : Quick Γ S) (l : bounded Γ.size (fun i => (S i).length))
    (e : ∀ i, Works (S i)) (r : ∀ i, Traceable (S i)) :
    Makes Γ (fun i => raw (S i)) (fun i => (S i).length) := by
  apply (make_split s e).join
  intro J Δ π p t
  apply t.test
  · exact (make_two ((p.get s).on _) ((p.small l).reindex Subtype.val)
      (fun _ => e _) (fun i => r _ i.property)).congr (by
        intro i; rw [raw,ite_eq_left i.property])
  exact ((leaf _ (X:=Bool)).cost _).congr (by intro i; rw [raw,i.property]; rfl)

end Reach.Bay
