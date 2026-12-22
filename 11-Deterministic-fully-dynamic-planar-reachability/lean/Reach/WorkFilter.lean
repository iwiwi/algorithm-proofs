module
public import Reach.RailHomeRun

@[expose] public section

/-! Filtering by tests that themselves require a charged computation. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X} {op : I → X → Bool}

omit [Store X] in
theorem filter_by_concat (l : List X) (p : X → Bool) :
    l.flatMap (fun x => if p x then [x] else []) = l.filter p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]; split <;> simp

theorem Quick.filterWork (q : Quick Γ L) (v : Each Γ L op (fun i _ => a i)) :
    Makes Γ (fun i => (L i).filter (op i)) (fun i => (L i).length * (a i+2)) := by
  apply Makes.congr _ (fun _ => filter_by_concat ..)
  apply (q.concatMap (op:=fun i x => if op i x then [x] else [])
    (w:=fun i _ => a i+1) ?_ (by intro; intro; intro; split <;> simp)).relax
  · intro i; rw [tally_const]; exact Nat.le_refl _
  intro J Δ π x p m t
  apply ((v _ _ _ p m t).relax (b:=fun j => a (π j)+1) (fun _ => Nat.le_succ _)).join
  intro K Ω ρ w d
  exact (d.ifTrue ((w.get t).cons (empty _)) (empty _)).cost _

theorem Few.filterWork (q : Few Γ L) (v : Each Γ L op (fun i _ => a i)) :
    Makes Γ (fun i => (L i).filter (op i)) a := by
  apply (q.read.filterWork @v).slow
  exact ((q.count.times a).scale 2).weaken (by
    intro i; rw [←Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega))

theorem Few.filter (q : Few Γ L) (v : Each Γ L op (fun _ _ => 0)) :
    Few Γ (fun i => (L i).filter (op i)) :=
  ⟨q.filterWork @v,q.count.ofLe (fun _ => List.length_filter_le ..)⟩

end Reach.Alg
