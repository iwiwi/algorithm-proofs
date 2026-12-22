module
public import Reach.PivotProcess
public import Reach.RoundCost

@[expose] public section

/-! Aggregate a family of variable-length computations, including all output cells. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X} {op : I → X → List Y} {w : I → X → Nat}

theorem Quick.collect (q : Quick Γ L) (h : Each Γ L op w) :
    Makes Γ (fun i => (L i).flatMap (op i))
      (fun i => tally (w i) (L i) + ((L i).flatMap (op i)).length) := by
  apply ((q.thread @h).relax (b:=fun i => tally (w i) (L i) + ((L i).flatMap (op i)).length)
    (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p t
  simp only [List.flatMap_def]
  exact t.flatten.relax (by intro j; simp only [List.length_map,tally]; omega)

theorem Quick.concatMap (q : Quick Γ L) (h : Each Γ L op w)
    (l : ∀ i, ∀ x ∈ L i, (op i x).length ≤ w i x) :
    Makes Γ (fun i => (L i).flatMap (op i)) (fun i => tally (w i) (L i)) := by
  apply (q.collect @h).slow
  apply ((tinyConst Γ 2).multiplied _).weaken
  intro i
  have r : ((L i).flatMap (op i)).length ≤ tally (w i) (L i) := by
    have d := l i
    clear h q l
    generalize L i = l at d ⊢
    induction l with
    | nil => simp
    | cons a b ih =>
      rw [List.flatMap_cons,List.length_append,tally_cons]
      simp only [List.forall_mem_cons] at d
      have := d.1
      have := ih d.2
      omega
  omega

omit [Store X] in
theorem tally_append (w : X → Nat) (a b : List X) :
    tally w (a ++ b) = tally w a + tally w b := by
  induction a with
  | nil => simp [tally_nil]
  | cons x a ih => rw [List.cons_append,tally_cons,tally_cons,ih]; omega

omit [Store X] in
theorem tally_length (w : X → Nat) (a : List X) : a.length ≤ tally w a :=
  Nat.le_add_left ..

omit [Store X] in
theorem tally_index {w : X → Nat} {L : List X} {x : X} (m : x ∈ L) : w x < tally w L := by
  induction L with
  | nil => contradiction
  | cons y l ih =>
    rw [tally_cons]
    rcases List.mem_cons.mp m with e|e
    · rw [e]; omega
    have := ih e; omega

end Reach.Alg
