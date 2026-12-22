module
public import Reach.BayIndex

@[expose] public section

/-! The computed two-list index implements the full contour interface and is built in soft linear time. -/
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

theorem indexed_nav (q : Quick Γ (fun i => index (P i))) (h : ∀ i b, (take (P i) b).Nodup) :
    Sweeps.Nav Γ (fun i => frame (take (P i))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b; cases b; exact q.first.first; exact q.second.first
  · intro b J Δ π x t z
    cases b
    · exact read_indexed (v:=fun i => (P i).1) q.first _ _ _ t z
    exact read_indexed (v:=fun i => (P i).2) q.second _ _ _ t z
  · intro J Δ π x t z
    have d := read_side (P:=fun i => P (π i)) (t.get q) (fun _ => h _ false) z
    exact (d.ifTrue (read_rank (v:=fun i => (P (π i)).2) (t.get q.second) (fun _ => h _ true) z)
      (read_rank (v:=fun i => (P (π i)).1) (t.get q.first) (fun _ => h _ false) z)).congr (by
        intro i; change _ = (take (P (π i)) (sideOf (take (P (π i))) (x i))).idxOf (x i)
        cases sideOf (take (P (π i))) (x i) <;> rfl)
  intro J Δ π x t z
  exact read_side (P:=fun i => P (π i)) (t.get q) (fun _ => h _ false) z

theorem make_index (a : Quick Γ P) (w : bounded Γ.size n) (d : ∀ i b, (take (P i) b).length ≤ n i) :
    Makes Γ (fun i => index (P i)) n :=
  ((make_lineIndex a.first (w.le (fun _ => d _ false))).relax (b:=n) (fun _ => d _ false)).pair
    ((make_lineIndex a.second (w.le (fun _ => d _ true))).relax (fun _ => d _ true))

theorem make_seats (s : Quick Γ S) (l : bounded Γ.size (fun i => (S i).length))
    (e : ∀ i, Works (S i)) : Makes Γ (fun i => seatsOf (S i)) (fun i => (S i).length) := by
  apply (make_borders s e).join
  intro J Δ π p q
  exact make_index q (p.small l) (fun _ b => (e _).short b)

theorem nav (a : Quick Γ (fun i => seatsOf (S i)))
    (g : ∀ i b, (take (borders (S i)) b).Nodup) : Sweeps.Nav Γ (fun i => view (S i)) :=
  indexed_nav (P:=fun i => borders (S i)) a g

end Reach.Bay
