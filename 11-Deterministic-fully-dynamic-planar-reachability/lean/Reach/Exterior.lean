module
public import Reach.ReplaceExit

@[expose] public section

/-! Eligibility at an edge between exterior parts depends on the
two local incident lists, including edges to the region. Their
interior target parts need not agree. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

def outside (p : Ends V E) (R : PredV V) (f : E) := ¬R (p f).1 ∧ ¬R (p f).2
def even (p : Ends V E) (R : PredV V) (m : PredV E) :=
  ∀ f, m f → (R (p f).1 ↔ R (p f).2)

structure Compare (p : Ends V E) (K : List E) (e : E) (R : PredV V)
    (L M : List E) (B C : V → VertexTree V) (k : Nat) : Prop where
  region : Region p K e R
  old : Frame p K e R L B k
  new : Frame p K e R M C k
  agree : Stable B C R

namespace Compare
variable (h : Compare p K e R L M B C k)
include h

theorem symm : Compare p K e R M L C B k := ⟨h.region,h.new,h.old,h.agree.symm⟩

theorem exits_sub (o : ¬R x) : exits p L B x ⊆ exits p M C x := by
  intro f l
  obtain ⟨u,g⟩ := (in_exits h.old.parts).mp l
  have n (y : V) (b : R y) : cell B x y = false :=
    Bool.eq_false_iff.mpr (fun v => o (h.old.closed _ _ (h.old.parts.same _ _ v) b))
  have ne : f ≠ e := by
    rintro rfl
    exact g ((n _ h.region.ends.1).trans (n _ h.region.ends.2).symm)
  apply (in_exits h.new.parts).mpr
  refine ⟨h.new.ver.rest _ (h.old.ver.sub u) ne,?_⟩
  rw [cell,← h.agree x o]
  exact g

theorem same_degrees (nd : L.Nodup) (nd' : M.Nodup) (o : ¬ R x) :
    qdeg p L B (rep B x) = qdeg p M C (rep C x) := by
  classical
  exact Nat.le_antisymm (Same.smaller (exits_nd nd) (h.exits_sub o))
    (Same.smaller (exits_nd nd') (h.symm.exits_sub o))

theorem same_ends (o : outside p R f) : qends p B f = qends p C f := by
  simp only [qends,relabel,rep,h.agree _ o.1,h.agree _ o.2]

theorem offers (nd : L.Nodup) (nd' : M.Nodup) (o : outside p R f)
    (u : eligible (qends p B) (member (live p L B)) (qdeg p L B) f) :
    eligible (qends p C) (member (live p M C)) (qdeg p M C) f := by
  obtain ⟨d,g⟩ := in_live.mp u.1
  have ne : f ≠ e := fun eq => o.1 (eq.symm ▸ h.region.ends.1)
  refine ⟨in_live.mpr ⟨h.new.ver.rest _ (h.old.ver.sub d) ne,?_⟩,?_⟩
  · change (qends p C f).1 ≠ (qends p C f).2
    rw [← h.same_ends o]; exact g
  change qdeg p M C (rep C _) + qdeg p M C (rep C _) ≤ _
  rw [← h.same_degrees nd nd' o.1,← h.same_degrees nd nd' o.2]
  exact u.2

theorem wider (m : PredV E) (a : selection p L B m) :
    Compare p K e (enlarge p K R B m) L M B C k := by
  have c := h.old.wider m
  exact ⟨h.old.grow h.region a,⟨h.old.ver,h.old.parts,c⟩,
    ⟨h.new.ver,h.new.parts,h.old.closed.transfer h.agree h.new.closed c (fun _ t => .inl t)⟩,
    fun _ u => h.agree _ (fun b => u (.inl b))⟩

end Compare
end Reach.Pairs
