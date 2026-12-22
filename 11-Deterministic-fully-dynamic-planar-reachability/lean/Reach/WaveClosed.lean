module
public import Reach.WaveAppend

@[expose] public section

/-! Every search finishes with a forward-closed marked set if the old marked set is closed. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
namespace Wave
variable {E : Arcs} {q : Queue X} {T : Tree X} {r : Seeds X}

def arc (E : Arcs) (u v : Nat) := (u,v) ∈ E

def Closed (E : Arcs) (T : Tree X) :=
  ∀ u v, marked T u → arc E u v → marked T v

def Covered (E : Arcs) (q : Queue X) :=
  ∀ u v, marked q.1 u → arc E u v → pending q v

theorem Closed.covered (h : Closed E T) (r : Seeds X) : Covered E (T,r) :=
  fun _ _ u a => .inl (h _ _ u a)

theorem empty_closed (E : Arcs) : Closed E (Tree.tip : Tree X) := by
  intro u v h; simp [marked,Tree.tip_get] at h

theorem marked_save (T : Tree X) (z : Nat × X) (v : Nat) :
    marked (T.save z) v ↔ marked T v ∨ z.1 = v := by
  by_cases h : z.1 = v <;> simp [marked,Tree.save,Tree.get_set,h]

theorem pending_offer (E : Arcs) (T : Tree X) (z : Nat × X) (r : Seeds X) (v : Nat)
    (h : pending (T,z::r) v) : pending (offer (group E) T z r) v := by
  have t : marked (offer (group E) T z r).1 v ↔ marked T v ∨ z.1 = v := by
    unfold offer; split
    · rename_i e
      exact iff_of_eq (propext ⟨Or.inl,fun q => q.elim id (fun a => a ▸ e)⟩)
    · exact marked_save ..
  rcases h with a | ⟨x,h⟩
  · exact .inl (t.mpr (.inl a))
  rcases List.mem_cons.mp h with m|m
  · exact .inl (t.mpr (.inr (congrArg Prod.fst m.symm)))
  right; refine ⟨x,?_⟩
  unfold offer; split
  · exact m
  · exact List.mem_append_right _ m

theorem Covered.step {z : Nat × X} (h : Covered E (T,z::r)) :
    Covered E (offer (group E) T z r) := by
  intro u v k a
  by_cases h' : marked T u
  · exact pending_offer E T z r v (h _ _ h' a)
  unfold offer at *
  split at k
  · exact False.elim (h' k)
  rename_i test
  have eq := ((marked_save _ _ _).mp k).resolve_left h'
  rw [ite_eq_right test]
  right
  refine ⟨z.2,List.mem_append_left _ ?_⟩
  exact List.mem_map.mpr ⟨v,bucket_mem.mpr (by rw [eq]; exact a),rfl⟩

theorem Covered.close {q : Queue X} (h : Covered E q) : Closed E (finish E q) := by
  match q with
  | (T,[]) =>
    rw [finish_nil]
    intro u v k a
    rcases h _ _ k a with p|⟨_,m⟩
    · exact p
    · contradiction
  | (T,z::r) => rw [finish_cons]; exact h.step.close
termination_by rank E q
decreasing_by exact cons_pays E T z r

theorem Closed.walk {s t : Nat} (h : Closed E T) (k : marked T s) (p : Path (arc E) s t) :
    marked T t := by
  induction p with
  | nil => exact k
  | step _ e ih => exact h _ _ ih e

theorem search_reached {s t : Nat} {x : X} (h : (s,x) ∈ r) (p : Path (arc E) s t) :
    marked (search E r) t :=
  ((empty_closed E).covered r).close.walk (grows E (.tip,r) s (.inr ⟨x,h⟩)) p

end Wave

end Reach.Alg
