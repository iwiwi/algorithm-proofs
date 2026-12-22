module
public import Reach.RailGroups

@[expose] public section

/-! Uniform field arithmetic for the three records, with constant record multiplicity. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}

theorem fast_center (q : Quick Γ x) : Quick Γ (fun i => center (x i)) :=
  (constant Γ 2).mul ((constant _ 0).code q)
theorem fast_tip (q : Quick Γ x) : Quick Γ (fun i => tip (x i)) :=
  (constant Γ 2).mul ((constant _ 1).code q)

theorem fast_leave (q : Quick Γ t) : Quick Γ (fun i => leave (t i)) :=
  let a := (constant _ 0).code q.first
  a.pair (((constant _ 1).code q.first).pair (((constant _ 2).code q.first).pair
    ((fast_center q.second.second.second.first).pair ((fast_tip q.first).pair
      (a.pair (flag _ true))))))

theorem fast_return (q : Quick Γ t) : Quick Γ (fun i => returnTo (t i)) :=
  let a := (constant _ 0).code q.first
  ((constant _ 1).code q.first).pair (a.pair (((constant _ 0).code q.second.second.first).pair
    ((fast_tip q.first).pair ((fast_center q.second.second.second.first).pair
      (a.pair (flag _ true))))))

theorem fast_cross (q : Quick Γ t) (d : Quick Γ b) :
    Quick Γ (fun i => cross (t i) (b i)) :=
  let o := q.second.first
  ((constant _ 2).code q.first).pair (((constant _ 2).code o).pair
    (((constant _ 1).code (d.ifTrue o q.first)).pair ((fast_tip q.first).pair
      ((fast_tip o).pair (((constant _ 1).code q.second.second.second.second.second).pair d)))))

theorem fast_match (s : Quick Γ N) (q : Quick Γ t) : Quick Γ (fun i => matchAt (N i) (t i)) :=
  (make_push s q).first.eqNat (make_push s q).second.first

theorem make_slice (s : Quick Γ N) (q : Quick Γ S) :
    Makes Γ (fun i => slice (N i) (S i)) (fun i => (S i).length) := by
  apply q.flatThin (op:=fun i => triple (N i))
  intro J Δ π t p _ y
  exact ⟨(fast_leave y).cons ((fast_return y).cons
    ((fast_cross y (fast_match (p.get s) y)).cons (empty _))),tinyConst _ 3⟩

theorem make_assign (s : Quick Γ N) (q : Quick Γ S) :
    Makes Γ (fun i => assign (N i) (S i)) (fun i => (S i).length) :=
  q.map (m:=fun i a => (fromId (N i) a,a)) (fun _ _ _ p _ t => (make_push (p.get s) t).first.pair t)

end Reach.Rails
