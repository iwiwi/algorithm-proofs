module
public import Reach.Shrink

@[expose] public section

/-! Peel toward an off-pivot exit if one exists. The at-pivot
exit count increases and never exceeds the degree in the host. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement Boundary
variable {V E : Type} {p : Ends V E} {t : PredV E} {U : List V} {X L : List E}
    {a : Signal V} {v w x : V} {e f : E}

def concentrated (p : Ends V E) (a : Signal V) (X : List E) (v : V) :=
  ∀ f, f ∈ X → gate p a f = v
def permitted (p : Ends V E) (a : Signal V) (X : List E) (v : V) :=
  X.length ≤ 2 ∨ concentrated p a X v

theorem pick_arm (z : Zone p t a X) (m : a v = true)
    (other : ∃ x, a x = true ∧ v ≠ x) (ac : Acyclic p t) :
    ∃ e w, Arm p t a v w e ∧
      (concentrated p a X v ∨ ∃ f, f ∈ X ∧ f ∉ fringe p t a e w X) := by
  by_cases all : concentrated p a X v
  · obtain ⟨x,q,h⟩ := other
    obtain ⟨e,w,a,_⟩ := through z m q h ac
    exact ⟨e,w,a,.inl all⟩
  · obtain ⟨f,u⟩ := Classical.not_forall.mp all
    obtain ⟨r,q⟩ := Classical.not_imp.mp u
    obtain ⟨e,w,h,t⟩ := through z m (z.gate_on r) (Ne.symm q) ac
    refine ⟨e,w,h,.inr ⟨f,r,fun y => ?_⟩⟩
    have b := (List.mem_filter.mp y).2
    rw [complement ac h.tree h.edge,near,t] at b
    contradiction

namespace Arm
variable (h : Arm p t a v w e)
include h

theorem keep_concentrated (ac : Acyclic p t) (all : concentrated p a X v) :
    concentrated p (branch p t a e w) (e::fringe p t a e w X) v := by
  intro f m
  rcases List.mem_cons.mp m with rfl|q
  · exact h.swap.gate_here ac
  · rw [gate_old q]
    exact all _ (List.mem_filter.mp q).1

theorem keep_permitted (ac : Acyclic p t) (perm : permitted p a X v)
    (ok : concentrated p a X v ∨ ∃ f, f ∈ X ∧ f ∉ fringe p t a e w X) :
    permitted p (branch p t a e w) (e::fringe p t a e w X) v := by
  rcases perm with few|s
  · rcases ok with a'|⟨f,u,k⟩
    · exact .inr (h.keep_concentrated ac a')
    · have le : (fringe p t a e w X).length ≤ X.length := List.length_filter_le _ _
      have ne : (fringe p t a e w X).length ≠ X.length := fun eq =>
        k (List.mem_filter.mpr ⟨u,List.length_filter_eq_length_iff.mp eq f u⟩)
      exact .inl (by rw [List.length_cons]; omega)
  · exact .inr (h.keep_concentrated ac s)

end Arm

variable [DecidableEq V]
def localEdges (p : Ends V E) (a : Signal V) (X : List E) (v : V) :=
  X.filter (fun f => decide (gate p a f = v))

theorem local_in : f ∈ localEdges p a X v ↔ f ∈ X ∧ gate p a f = v := by
  simp [localEdges]
theorem local_star (z : Zone p t a X) (s : Data p t U L) (v : V) :
    localEdges p a X v ⊆ star p v L := by
  intro f m
  obtain ⟨u,q⟩ := local_in.mp m
  refine (star_mem _ _ _ _).mpr ⟨s.contains _ ((z.cuts _).mp u).1,?_⟩
  rw [← q]
  unfold gate; split
  · exact .inl rfl
  · exact .inr rfl

variable [DecidableEq E]
theorem pivot_limit (z : Zone p t a X) (s : Data p t U L) (v : V) :
    (localEdges p a X v).length ≤ 3 :=
  Nat.le_trans (Same.smaller (z.distinct.filter _) (local_star z s v)) (s.sub v)

theorem slots_left (z : Zone p t a X) (s : Data p t U L) (h : Arm p t a v w e) :
    (localEdges p a X v).length + 1 ≤ 3 := by
  have sub : e :: localEdges p a X v ⊆ star p v L := by
    intro f m
    rcases List.mem_cons.mp m with rfl|q
    · refine (star_mem _ _ _ _).mpr ⟨s.contains _ h.tree,?_⟩
      rcases h.edge with k|k <;> simp [meets,k]
    · exact local_star z s v q
  have nd := List.nodup_cons.mpr
    (show e ∉ localEdges p a X v ∧ (localEdges p a X v).Nodup from
      ⟨fun m => h.fresh z (local_in.mp m).1,z.distinct.filter _⟩)
  exact Nat.le_trans (Same.smaller nd sub) (s.sub v)

theorem must_fit (z : Zone p t a X) (s : Data p t U L) (h : Arm p t a v w e)
    (perm : permitted p a X v) : X.length ≤ 2 := by
  rcases perm with few|all
  · exact few
  · have q := slots_left z s h
    have eq : localEdges p a X v = X :=
      List.filter_eq_self.mpr (fun _ m => decide_eq_true (all _ m))
    rw [eq] at q
    omega

theorem gain (z : Zone p t a X) (ac : Acyclic p t) (h : Arm p t a v w e) :
    (localEdges p a X v).length + 1 ≤
      (localEdges p (branch p t a e w) (e::fringe p t a e w X) v).length := by
  have nd := List.nodup_cons.mpr
    (show e ∉ localEdges p a X v ∧ (localEdges p a X v).Nodup from
      ⟨fun m => h.fresh z (local_in.mp m).1,z.distinct.filter _⟩)
  apply Same.smaller nd
  intro f m
  rcases List.mem_cons.mp m with rfl|k
  · exact local_in.mpr ⟨.head _,h.swap.gate_here ac⟩
  obtain ⟨u,q⟩ := local_in.mp k
  have l : f ∈ fringe p t a e w X := List.mem_filter.mpr ⟨u,by
    rw [q,complement ac h.tree h.edge,near,at_self]; rfl⟩
  exact local_in.mpr ⟨.tail _ l,(Arm.gate_old l).trans q⟩

end Reach.Centre
