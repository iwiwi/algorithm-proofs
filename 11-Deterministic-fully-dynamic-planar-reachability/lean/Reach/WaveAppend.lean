module
public import Reach.WaveEnergy

@[expose] public section

/-! A stack reaches quiescence on each prefix before any seed of the suffix is inspected. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
namespace Wave
variable {E : Arcs} {q : Queue X} {T : Tree X} {r : Seeds X}

theorem cons_pays (E : Arcs) (T : Tree X) (z : Nat × X) (r : Seeds X) :
    rank E (offer (group E) T z r) < rank E (T,z::r) :=
  Nat.lt_of_le_of_lt (Nat.le_add_left ..) (pays E (T,z::r) rfl)

theorem offer_append (D : Tree (List Nat)) (T : Tree X) (z : Nat × X) (p r : Seeds X) :
    offer D T z (p++r) = ((offer D T z p).1,(offer D T z p).2++r) := by
  simp [offer]; split <;> simp

theorem finish_append (E : Arcs) (T : Tree X) (p r : Seeds X) :
    finish E (T,p++r) = finish E (finish E (T,p),r) := by
  match p with
  | [] => rw [finish_nil]; rfl
  | z::l =>
    rw [List.cons_append,finish_cons,finish_cons E T z,offer_append]
    exact finish_append E (offer (group E) T z l).1 (offer (group E) T z l).2 r
termination_by rank E (T,p)
decreasing_by exact cons_pays E T z l

theorem preserves (E : Arcs) (q : Queue X) (n : Nat) (a : X)
    (h : q.1.get n = some a) : (finish E q).get n = some a := by
  match q with
  | (T,[]) => rw [finish_nil]; exact h
  | (T,z::r) =>
  rw [finish_cons]
  apply preserves E (offer (group E) T z r) n a
  unfold offer
  split
  · exact h
  rename_i k
  have ne : z.1 ≠ n := by
    intro eq
    have t : T.get n = some a := h
    simp [eq,t] at k
  simp only [Tree.save,Tree.get_set,ite_eq_right ne]; exact h
termination_by rank E q
decreasing_by subst_vars; exact cons_pays E T z r

def marked (T : Tree X) (x : Nat) := (T.get x).isSome = true

def pending (q : Queue X) (x : Nat) := marked q.1 x ∨ ∃ a, (x,a) ∈ q.2

theorem grows (E : Arcs) (q : Queue X) (x : Nat) (h : pending q x) :
    marked (finish E q) x := by
  rcases h with h | ⟨v,h⟩
  · obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨a,preserves E q x a e⟩
  obtain ⟨T,r⟩ := q
  change (x,v) ∈ r at h
  obtain ⟨p,l,eq⟩ := List.append_of_mem h
  change marked (finish E (T,r)) x
  rw [eq,finish_append,finish_cons]
  let U := finish E (T,p)
  have active : marked (offer (group E) U (x,v) l).1 x := by
    unfold offer marked
    split
    · assumption
    · simp [Tree.save,Tree.get_set]
  obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp active
  exact Option.isSome_iff_exists.mpr ⟨a,preserves E _ x a e⟩

end Wave

end Reach.Alg
