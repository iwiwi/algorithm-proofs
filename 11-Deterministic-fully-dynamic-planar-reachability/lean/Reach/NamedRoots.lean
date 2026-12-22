module
public import Reach.AbsentForks

@[expose] public section

/-! A stable numeric name exposes the actual ordered logical
layout. A budget for changed binary subtrees bounds layout edits. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}
variable {N : V → Nat} {old : Cache} {l : Layout} {d' w' : VertexTree V}

def fake (N : V → Nat) : Point V Unit → Nat
  | .inl x => N x
  | .inr _ => 0

noncomputable def render (N : V → Nat) (t : VertexTree V) := t.display (fake N)

def SavedRoots (N : V → Nat) (B : V → VertexTree V) (old : Cache) :=
  ∀ x, cached old (render N (B x)) ∨ ∃ v, B x = .leaf v

theorem Occurs.recorded (g : Occurs d' w') (ok : Consistent old) (N : V → Nat)
    (h : cached old (render N w')) : cached old (render N d') := by
  induction g with
  | here => exact h
  | @under a c b _ ih =>
    rw [render,VertexTree.display] at h
    exact ih (ok.children _ _ h b)

theorem unfold_record (h : l.branchOf (render N d')) :
    ∃ t, Occurs t d' ∧ render N t = l := by
  induction d' with
  | leaf v => exact ⟨_,.here,Eq.symm h⟩
  | fork a c ih =>
    rw [render,VertexTree.display,Layout.branchOf] at h
    rcases h with rfl|⟨b,z⟩
    · exact ⟨_,.here,rfl⟩
    obtain ⟨t,w,f⟩ := ih b z
    exact ⟨_,.under _ w,f⟩

theorem disappearing (h : SavedRoots N B old) (ok : Consistent old)
    (m : l ∈ Layout.misses old (render N (C x))) :
    ∃ t, diff B C t ∧ render N t = l := by
  have r := Layout.missed m
  obtain ⟨t,u,q⟩ := unfold_record r.1
  refine ⟨_,⟨⟨x,u⟩,?_⟩,q⟩
  rintro ⟨v,g⟩
  rcases h v with o|⟨w,b⟩
  · exact r.2.2 (q ▸ g.recorded ok N o)
  rw [b] at g
  cases g
  rw [← q] at r
  exact r.2.1

theorem edits_of_diff (h : SavedRoots N B old) (ok : Consistent old)
    (d : Budget (diff B C) i) (v : l = render N (C x)) (u : l.Partition) :
    edits old l ≤ 3*i+1 := by
  apply Layout.bound_edits ok u
  subst l
  exact push d (render N) (fun _ g => disappearing h ok g)

end Reach.Pairs
