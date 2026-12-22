module
public import Reach.Parts

@[expose] public section

/-! Acyclicity survives contraction, by a cut coordinate for each
surviving edge. Degree counts use distinct original labels. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}

theorem label_nd (nd : L.Nodup) (nl : ∀ e, e ∈ L → (p e).1 ≠ (p e).2)
    (x : V) : (star p x L).Nodup := by
  induction L with
  | nil => exact .nil
  | cons e l ih =>
    obtain ⟨m,h⟩ := List.nodup_cons.mp nd
    have n := ih h (fun f z => nl _ (List.mem_cons_of_mem _ z))
    have a := nl e (.head _)
    have b : e ∉ star p x l := fun u => m ((star_mem _ _ _ _).mp u).1
    rw [star]
    split <;> split <;> simp_all

theorem exits_nd (nd : L.Nodup) : (exits p L B x).Nodup :=
  label_nd (live_nd nd) (fun _ h => (in_live.mp h).2) _

omit [DecidableEq V] in
theorem path_const {A : Type} {g : Rel V} (f : V → A)
    (h : ∀ x y, g x y → f x = f y) (r : Path g x y) : f x = f y := by
  induction r with
  | nil => rfl
  | step _ e ih => exact ih.trans (h _ _ e)

namespace Parts
variable (s : Parts p L B k)
include s

theorem flat (h : e ∈ live p L B) (x : V) :
    axis p (member L) e x = axis p (member L) e (rep B x) := by
  apply path_const _ _ (s.conn x _ _ (s.inside _) (s.here _))
  rintro y z ⟨f,⟨l,r⟩,j⟩
  apply stays l j
  intro eq
  subst f
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp r
  exact (in_live.mp h).2 ((s.mark.mp a).symm.trans (s.mark.mp b))

theorem projected (a : Acyclic p (member L)) :
    Acyclic (qends p B) (member (live p L B)) := by
  intro e m g
  have bound : ∀ x y, links (qends p B) (Free.remove (member (live p L B)) e) x y →
      axis p (member L) e x = axis p (member L) e y := by
    rintro x y ⟨f,⟨l,r⟩,j⟩
    have d : axis p (member L) e (qends p B f).1 =
        axis p (member L) e (qends p B f).2 :=
      (s.flat m _).symm.trans
        ((stays (p:=p) (v:=(p f).1) (w:=(p f).2) (t:=member L) (in_live.mp l).1 (.inl rfl) r).trans (s.flat m _))
    rcases j with z|z <;> rw [z] at d
    · exact d
    exact d.symm
  have d := path_const _ bound g
  exact differs a (in_live.mp m).1 (.inl rfl)
    ((s.flat m _).trans (d.trans (s.flat m _).symm))

theorem bounded (nd : L.Nodup) (c : Cubic p L) (x : V) :
    qdeg p L B (rep B x) ≤ 3 := by
  apply by_list (exits_nd nd)
    (P := fun e => e ∈ L ∧ cut p (cell B x) e) _ (fun _ g => (in_exits s).mp g)
  have h := s.valid x
  unfold cell
  cases b : B x with
  | leaf v =>
    refine ⟨star p v L,c v,?_⟩
    intro e q
    refine (star_mem _ _ _ _).mpr ⟨q.1,?_⟩
    have ne := q.2
    simp [cut,VertexTree.set,unit,meets] at *
    grind
  | fork t d =>
    rw [b,VertexTree.valid] at h
    exact h.2.1.sub (by decide) (fun _ z => z)

theorem cubic (nd : L.Nodup) (c : Cubic p L) :
    Cubic (qends p B) (live p L B) := by
  intro v
  by_cases h : 0 < qdeg p L B v
  · obtain ⟨e,_,u⟩ := edge_at h
    rcases u with rfl|rfl <;> exact s.bounded nd c _
  exact Nat.le_trans (Nat.le_of_not_gt h) (by decide)

end Parts
end Reach.Pairs
