module
public import Reach.IndexSets

@[expose] public section

/-! Charge every attempted source-block pair, including the
pairs that turn out to have no outgoing link. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

theorem listings {E' : Rel Nat} (h : Family (Real E' pos n)) (g : Agrees E' pos v l)
    (q : Ordered n v) (fuel : Same.depth v.length < k) :
    let L := annotate n pos k l v []
    (∀ b, b ∈ L → complete n b) ∧ Scans 3 v.length v.length (visits L) := by
  induction k generalizing v l with
  | zero => omega
  | succ k ih =>
    by_cases small : v.length < 4
    · rw [annotate,ite_eq_left small,List.append_nil]
      refine ⟨?_,.finish (by rw [leaf_listing]; exact Nat.mul_le_mul_right _ (by omega))⟩
      intro b t
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp t
      exact ⟨q,((tiny g q small).good _ m).source⟩
    let o := prepare l pos n v
    have big : 4 ≤ v.length := by omega
    have r : Ready n E' pos v l o := ready h g q big
    obtain ⟨a,b⟩ := ih r.left r.earlier (by have := decrease big r.tight; omega)
    obtain ⟨c,d⟩ := ih r.right r.later (by have := decrease big r.short; omega)
    obtain ⟨j,m,z⟩ := balanced h g q
    have e := written h g q j
    have f := written h g q m
    have len : o.r.length + o.s.length ≤ v.length :=
      (split_size q g z (child_eq q e f _ _ (inside o.decision))
        (child_eq q e f _ _ (outside o.decision))).2.2.1
    rw [annotate,ite_eq_right small]
    dsimp only
    rw [annotate_append n pos k o.left o.r]
    constructor
    · intro z u
      simp only [List.mem_cons,List.mem_append] at u
      rcases u with rfl|rfl|u|u
      · exact ⟨q,e.quality.source⟩
      · exact ⟨q,f.quality.source⟩
      · exact a z u
      exact c z u
    let L := annotate n pos k o.left o.r []
    let R := annotate n pos k o.right o.s []
    change Scans _ _ _ (v.length + (v.length + visits (L++R)))
    rw [visits_join,← Nat.add_assoc,← Nat.add_assoc]
    exact .split big r.tight r.short len (by omega) b d

end Reach.Code
