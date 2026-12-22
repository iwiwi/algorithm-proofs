module
public import Reach.IndexBuild

@[expose] public section

/-! For each record, the best witness or a verified absence report. The input sizes add, even for dense comparison relations. -/
namespace Reach.Range
open Alg Word
variable {I J X Y Z : Type} {Γ : Env I} {P : X → Y → Prop} {h : Y → Nat} {B i j : Nat}
  {x : X} {y z : Y} {L R : List Y}
variable [Store X] [Store Y] {b : Bool} {D : Covering X Y P}
  {T : I → Tree Y} {p q : I → Option Y} {A : I → List Y}

def select (D : Covering X Y P) (b : Bool) (h : Y → Nat) (L : List Y) (x : X) :=
  seek D b h (index D b h L) x

theorem selected (D : Covering X Y P) (b : Bool) (h : Y → Nat) (L : List Y) (x : X) :
    Top b h (fun y => y ∈ L ∧ P x y) (select D b h L x) := seek_spec ..

theorem select_all {Q : I → List X} (D : Covering X Y P) (b : Bool) (k : Fast h)
    (v : Quick Γ Q) (u : Quick Γ A) :
    Makes Γ (fun i => (Q i).map (fun x => (x,select D b h (A i) x)))
      (fun i => (Q i).length + (A i).length) := by
  apply ((build D b k u).relax (b:=fun i => (Q i).length + (A i).length)
    (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p t
  exact ((p.get v).map (m:=fun j x => (x,select D b h (A (π j)) x))
    (fun _ _ _ w _ q => q.pair (fast_seek D b k (w.get t) q))).relax
      (fun _ => Nat.le_add_right ..)

theorem select_lookup {Q : I → X} (D : Covering X Y P) (b : Bool) (k : Fast h)
    (v : Quick Γ Q) (u : Quick Γ A) :
    Makes Γ (fun i => select D b h (A i) (Q i)) (fun i => (A i).length) := by
  apply (build D b k u).join
  intro J Δ π p t
  exact (fast_seek D b k t (p.get v)).cost _

end Reach.Range
