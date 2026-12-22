module
public import Reach.DepthRefine

@[expose] public section

/-! Word bounds along the entire traversal. No hypothesis about how many times a vertex may be proposed. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

def fits (B : Nat) (E : Wave.Arcs) (q : Job) :=
  valid B (put q) ∧ q.1.2 + rank E q < B

theorem grows (D : Tree (List Nat)) (q : Job) : (step D q).1.2 ≤ q.1.2 + 1 := by
  obtain ⟨S,_|⟨⟨b,p,x,c⟩,r⟩⟩ := q
  · exact Nat.le_succ _
  cases b
  · exact Nat.le_refl _
  simp only [step]; split <;> first | exact Nat.le_succ _ | exact Nat.le_refl _

theorem advances {B : Nat} (h : fits B E q) (d : cont q = true) :
    (step (group E) q).1.2 + rank E (step (group E) q) < B := by
  have := h.2; have := pay E q d; have := grows (group E) q; omega

theorem fits_step {B : Nat} (b : 1 < B) (a : valid B (put E))
    (h : fits B E q) (d : cont q = true) : fits B E (step (group E) q) := by
  have k := advances h d
  refine ⟨?_,k⟩
  obtain ⟨S,_|⟨⟨f,p,x,c⟩,r⟩⟩ := q
  · contradiction
  have s : valid B (put S) := h.1.1
  have t : valid B (put (p,x,c)) := h.1.2.2.1.2
  have z : valid B (put r) := h.1.2.2.2
  have w : valid B (put (step (group E) (S,(f,p,x,c)::r)).1.2) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right ..) k
  cases f
  · exact ⟨⟨Tree.copies_save b s.1 (show valid B (put (x,p,c,S.2)) from
      ⟨t.2.1,t.1,t.2.2,s.2⟩),w⟩,z⟩
  cases m : (S.1.get x).isSome with
  | true => simpa only [step,m,ite_true] using (show valid B (put (S,r)) from ⟨s,z⟩)
  | false =>
    simp only [step,m,Bool.false_eq_true,ite_false,openCall] at w ⊢
    refine ⟨⟨Tree.copies_save b s.1 (show valid B (put (x,p,S.2,S.2)) from
      ⟨t.2.1,t.1,s.2,s.2⟩),w⟩,(valid_list b).mpr ?_⟩
    intro j g
    rcases List.mem_append.mp g with g|g
    · obtain ⟨u,m,rfl⟩ := List.mem_map.mp g
      obtain ⟨v,l,rfl⟩ := List.mem_map.mp m
      have t' := (valid_list b).mp a _ (bucket_mem.mp l)
      exact ⟨b,t.2.1,t'.2,show 0 < B by omega⟩
    rcases List.mem_cons.mp g with rfl|g
    · exact ⟨show 0 < B by omega,t.1,t.2.1,s.2⟩
    exact (valid_list b).mp z _ g

end Reach.DF
