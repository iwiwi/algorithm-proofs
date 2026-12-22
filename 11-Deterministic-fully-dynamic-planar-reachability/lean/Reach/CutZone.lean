module
public import Reach.Zones

@[expose] public section

/-! The fringe of a peeled branch consists exactly of its stem plus
the old fringe whose interior endpoints lie in the branch. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement Boundary
variable {V E : Type} {p : Ends V E} {t : PredV E} {X : List E}
    {a : Signal V} {v w x y : V} {e f : E}

namespace Arm
variable (h : Arm p t a v w e)
include h

theorem swap : Arm p t a w v e := ⟨h.stop,h.start,h.tree,h.edge.symm⟩

theorem active_here : active p t a e := by
  refine ⟨h.tree,?_⟩
  rcases h.edge with q|q <;> simp [internal,q,h.start,h.stop]

theorem fresh (z : Zone p t a X) : e ∉ X := by
  intro m
  have i := Bool.and_eq_true_iff.mp h.active_here.2
  exact ((z.cuts _).mp m).2 (i.1.trans i.2.symm)

theorem on (ac : Acyclic p t) : branch p t a e v w = true := by
  simp [branch,h.stop,far,differs ac h.tree h.edge]

theorem divide (ac : Acyclic p t) :
    Division p a (fun b => if b then branch p t a e v else branch p t a e w) := by
  refine ⟨?_,?_,⟨e,v,w,h.edge,h.swap.on ac,h.on ac⟩⟩
  · intro x
    cases g : far p t e v x
    · exact ⟨fun s => ⟨false,by simp [branch,s,complement ac h.tree h.edge,near,g]⟩,
        fun ⟨i,m⟩ => by cases i <;> exact (Bool.and_eq_true_iff.mp m).1⟩
    · exact ⟨fun s => ⟨true,by simp [branch,s,g]⟩,
        fun ⟨i,m⟩ => by cases i <;> exact (Bool.and_eq_true_iff.mp m).1⟩
  · intro i k x
    cases i <;> cases k <;> simp [branch,complement ac h.tree h.edge,near] <;> grind

theorem cuts_here (ac : Acyclic p t) :
    cut p (branch p t a e v) e := by
  have q := h.on ac
  have s : branch p t a e v v = false := by simp [branch,at_self]
  rcases h.edge with k|k <;> simp [cut,k,q,s]

theorem gate_here (ac : Acyclic p t) : gate p (branch p t a e v) e = w := by
  have q := h.on ac
  have s : branch p t a e v v = false := by simp [branch,at_self]
  rcases h.edge with k|k <;> simp [gate,k,q,s]

omit h in
theorem retain (m : t f) (ne : f ≠ e) :
    cut p (branch p t a e v) f ↔ cut p a f ∧ far p t e v (gate p a f) = true := by
  have u := stays m (show joins p f (p f).1 (p f).2 from .inl rfl) ne
  unfold cut branch gate far
  rw [u]
  cases k : a (p f).1 <;> cases l : a (p f).2 <;> cases s : axis p t e v <;>
    cases q : axis p t e (p f).2 <;> simp [u,q]

omit h in
theorem gate_old (m : f ∈ fringe p t a e v X) :
    gate p (branch p t a e v) f = gate p a f := by
  obtain ⟨s,n⟩ := List.mem_filter.mp m
  cases k : a (p f).1
  · simp [gate,branch,k]
  · simp [gate,k] at n
    simp [gate,branch,n,k]

theorem path_in (z : Zone p t a X) (q : branch p t a e v x = true) :
    Path (links p (active p t (branch p t a e v))) w x := by
  have route := z.span _ _ h.stop (Bool.and_eq_true_iff.mp q).1
  induction route with
  | nil => exact .nil
  | @step b c _ step ih =>
    obtain ⟨f,m,j⟩ := step
    by_cases same : f = e
    · subst f
      have ne : c ≠ v := by
        intro y; rw [y,branch,at_self,Bool.and_false] at q; contradiction
      have eq : c = w := by
        rcases h.edge with k|k <;> rcases j with l|l <;> rw [k] at l <;> simp at l <;> grind
      subst c; exact .nil
    have u := (Bool.and_eq_true_iff.mp q).2
    have d : far p t e v b = true := by
      rw [far,stays m.1 j same]
      exact u
    have r := m.2
    have i : internal p (branch p t a e v) f = true := by
      rcases j with j|j <;> simp [internal,j,branch,d,u] at r ⊢ <;> exact r
    have b' : branch p t a e v b = true := by
      rcases j with j|j <;> simp [internal,j,branch,d] at i ⊢ <;> grind
    exact (ih b').step ⟨f,⟨m.1,i⟩,j⟩

theorem peel (z : Zone p t a X) (ac : Acyclic p t) :
    Zone p t (branch p t a e v) (e::fringe p t a e v X) := by
  refine ⟨⟨w,h.on ac⟩,fun _ _ r s => (reverse (h.path_in z r)).trans (h.path_in z s),
    List.nodup_cons.mpr ⟨fun m => h.fresh z (List.mem_filter.mp m).1,z.distinct.filter _⟩,?_⟩
  intro f
  by_cases k : f = e
  · subst f; simp [h.tree,h.cuts_here ac]
  · rw [List.mem_cons,fringe,List.mem_filter,z.cuts]
    exact ⟨fun m => by
      obtain ⟨⟨q,r⟩,s⟩ := m.resolve_left k
      exact ⟨q,(retain q k).mpr ⟨r,s⟩⟩,
      fun ⟨q,r⟩ => .inr ⟨⟨q,((retain q k).mp r).1⟩,((retain q k).mp r).2⟩⟩

end Arm
end Reach.Centre
