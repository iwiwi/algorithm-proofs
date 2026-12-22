module
public import Reach.ChosenCost

@[expose] public section

/-! Numerical enumeration without repetitions. The seen dictionary stores only Boolean values. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

def insertNew (t : Tree Bool × List Nat) (x : Nat) :=
  if (t.1.get x).isSome then t else (t.1.set x (some true),x::t.2)
def accumulate (l : List Nat) := l.foldl insertNew (.tip,[])
def uniques (l : List Nat) := (accumulate l).2

theorem seen_accumulate (l : List Nat) :
    (∀ x, ((accumulate l).1.get x).isSome ↔ x ∈ l) ∧
    (∀ x, x ∈ uniques l ↔ x ∈ l) ∧ (uniques l).Nodup ∧ (uniques l).length ≤ l.length := by
  induction l using Word.backInd with
  | nil => simp [uniques,accumulate,Tree.tip_get]
  | append_singleton l y ih =>
    have e : accumulate (l++[y]) = insertNew (accumulate l) y := by simp [accumulate]
    obtain ⟨t,m,d,h⟩ := ih
    by_cases p : y ∈ l
    · rw [insertNew,ite_eq_left ((t y).mpr p)] at e
      have f : uniques (l++[y]) = uniques l := congrArg Prod.snd e
      rw [f,e]
      simp only [t,m,List.mem_append,List.mem_singleton,List.length_append,List.length_cons,
        List.length_nil]
      grind
    rw [insertNew,ite_eq_right (mt (t y).mp p)] at e
    have f : uniques (l++[y]) = y::uniques l := congrArg Prod.snd e
    rw [e,f]
    simp only [Tree.get_set,List.mem_cons,List.mem_append,m,List.nodup_cons,
      List.length_cons,List.length_append,List.length_nil]
    grind

theorem unique_mem {L : List Nat} : x ∈ uniques L ↔ x ∈ L := (seen_accumulate L).2.1 x
theorem unique_nodup (L : List Nat) : (uniques L).Nodup := (seen_accumulate L).2.2.1
theorem unique_le (L : List Nat) : (uniques L).length ≤ L.length := (seen_accumulate L).2.2.2

theorem fast_unique {l : I → List Nat} (q : Quick Γ l) :
    Makes Γ (fun i => uniques (l i)) (fun i => (l i).length) := by
  have h : Copies insertNew := by
    intro B u t x p k
    unfold insertNew
    split
    · exact p
    exact ⟨Tree.valid_set (v:=some true) u p.1 ⟨u,u⟩ _,u,k,p.2⟩
  exact (q.foldCopy ((leaf _).pair (empty _)) h (fun _ _ _ t x =>
    (t.first.get x).isSome.ifTrue t
      ((t.first.set x (flag _ true).some).pair (x.cons t.second)))).second

end Reach.Alg
