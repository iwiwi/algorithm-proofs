module
public import Reach.HubCorrect

@[expose] public section

/-! Uniform RAM evaluation of the assignment, including wiring duplication and all entries of the search stack. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}
variable {A B : I → Wiring} {a : I → Nat} {L R : I → List (Nat × Nat)}
  {W T : Wiring}

theorem bit_fast (l : Bool) : Fast (fun x => bit (x,l)) :=
  fun w => w.code (constant _ (if l then 1 else 0))

theorem literal_fast (l : Bool) : Fast (fun x => address (x,l)) :=
  fun w => (constant _ 0).code (bit_fast l w)

theorem Built.channel (l r : Bool) (v : Built Γ A a) :
    Built Γ (fun i => Hub.channel l r (A i)) a := by
  refine ⟨?_,v.count.weaken (by intro i; simp [Hub.channel,volume])⟩
  apply v.work.join
  intro J Δ π p q
  exact ((q.first.map (m:=fun _ (z : Nat × Nat) => (bit (z.1,l),z.2))
    (fun _ _ _ _ _ w => (bit_fast l w.first).pair w.second)).slow (v.get p).first).pair
    ((q.second.map (m:=fun _ (z : Nat × Nat) => (bit (z.1,r),z.2))
      (fun _ _ _ _ _ w => (bit_fast r w.first).pair w.second)).slow (v.get p).second)

theorem wired (v : Built Γ A a) (u : Built Γ B a) :
    Built Γ (fun i => wire (A i) (B i)) a := by
  have d := ((v.channel false false).plus (v.channel true true)).plus
    ((u.channel false true).plus (u.channel true false))
  exact d.plus d.rev

theorem sow : Sparse seed := by
  intro I Γ x q
  exact (single ((literal_fast false q).pair (flag _ false))).append
    (single ((literal_fast true q).pair (flag _ true)))

theorem solve {Q : I → List Nat} (v : Built Γ A a) (u : Built Γ B a)
    (r : Quick Γ Q) (k : Soft Γ (fun i => (Q i).length) a) :
    Makes Γ (fun i => run (A i) (B i) (Q i)) a := by
  have d := wired v u
  apply d.work.join
  intro J Δ π p q
  have b := (d.get p).count
  apply ((launch q).slow b).join
  intro K Ω ρ t h
  apply ((p.compose t).lift ((Sparse.linear sow r).slow k)).join
  intro Z Ξ σ w z
  apply ((w.get h).search z).slow
  refine Soft.plus ?_ (Soft.reindex ((p.compose t).compose w) ((Sparse.size sow r).chain k))
  exact (Soft.reindex (t.compose w) b).weaken (by intro i; simp [size])

end Reach.Hub
