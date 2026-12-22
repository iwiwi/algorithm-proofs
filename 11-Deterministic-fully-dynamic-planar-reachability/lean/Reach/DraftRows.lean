module
public import Reach.Sheet

@[expose] public section

/-! Output a real pivot row and all the ranges on its targets.
The proof uses reachability agreement only on positions in the
current subproblem. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def draft (l : List Arc) (pos : Nat → Nat) (n p : Nat) (v : List Nat) : Block :=
  let B := mask l pos p v
  let F := rangeRows l (targets pos n p B) n
  ⟨B,p,save v (fun x => F (pos x))⟩

theorem mask_sub (l pos p v) : mask l pos p v ⊆ v :=
  fun _ m => (List.mem_filter.mp m).1

theorem mask_order (q : Ordered n v) (l pos p) : Ordered n (mask l pos p v) :=
  ⟨fun _ u => q.valid _ (mask_sub _ _ _ _ u),q.sorted.filter _⟩

theorem seen_eq (g : Agrees H pos v l) (m : p ∈ v) (z : x ∈ v) :
    seen H pos n p v x = reaches (present l) (targets pos n p (mask l pos p v)) (pos x) := by
  funext i
  apply propext
  rw [hit_targets]
  constructor
  · rintro ⟨_,y,u,b,f,e⟩
    exact ⟨_,(mask_iff g m).mpr ⟨u,b⟩,(g _ _ z u).mpr f,e⟩
  rintro ⟨y,a,f,e⟩
  obtain ⟨u,b⟩ := (mask_iff g m).mp a
  exact ⟨z,y,u,b,(g _ _ z u).mp f,e⟩

theorem draft_exact (g : Agrees H pos v l) (q : Ordered n v) (m : p ∈ v) (x : Nat) :
    Bounds (seen H pos n p v x) ((draft l pos n p v).row x) := by
  unfold draft
  dsimp only
  rw [save_eq]
  split
  · rename_i b
    rw [seen_eq g m b]
    exact range_exact l p (mask_order q l pos p) pos (pos x)
  rename_i b; exact fun i d => b d.1

theorem draft_quality (q : Ordered n v) (l pos p) :
    Quality n v (draft l pos n p v) := by
  refine ⟨mask_order q _ _ _,mask_sub _ _ _ _,?_⟩
  intro x t
  apply Classical.byContradiction
  intro h
  simp [draft,save_eq,h] at t

theorem draft_report (h : Family (Real H pos n)) (g : Agrees H pos v l)
    (q : Ordered n v) (m : p ∈ v) :
    serves n (draft l pos n p v) x y ↔
      x ∈ v ∧ y ∈ v ∧ Path H (pos x) (pos y) ∧ Path H (pos p) (pos y) := by
  change y ∈ mask l pos p v ∧ _ ↔ _
  rw [mask_iff g m]
  constructor
  · rintro ⟨⟨u,t⟩,s⟩
    obtain ⟨w,i⟩ := (span_iff q m h (draft_exact g q m x) u t).mp s
    exact ⟨w,u,i,t⟩
  rintro ⟨w,u,i,t⟩
  exact ⟨⟨u,t⟩,(span_iff q m h (draft_exact g q m x) u t).mpr ⟨w,i⟩⟩

end Reach.Brush
