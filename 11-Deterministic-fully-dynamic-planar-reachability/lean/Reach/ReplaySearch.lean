module
public import Reach.RAMResult

@[expose] public section

/-! A grouped evaluator and an invariance lemma for replaying small test cases. The timed programs are unchanged. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Wave

def grouped (D : Tree (List Nat)) : Nat → Queue X → Tree X
  | 0, q => q.1
  | _+1, (T,[]) => T
  | k+1, (T,z::r) => grouped D k (offer D T z r)

theorem grouped_eq (E : Arcs) (k : Nat) (q : Queue X) (h : rank E q ≤ k) :
    grouped (group E) k q = finish E q := by
  induction k generalizing q with
  | zero =>
    obtain ⟨T,_|⟨z,r⟩⟩ := q
    · exact (finish_nil ..).symm
    simp [rank] at h
  | succ k ih =>
    obtain ⟨T,_|⟨z,r⟩⟩ := q
    · exact (finish_nil ..).symm
    rw [grouped,finish_cons]
    exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (cons_pays E T z r) h))

def search (E : Arcs) (r : Seeds X) :=
  grouped (group E) (rank E (.tip,r)) (.tip,r)

theorem search_eq (E : Arcs) (r : Seeds X) :
    search E r = Wave.search E r := grouped_eq E _ _ (Nat.le_refl _)

theorem same_label (E F : Arcs) (v : Nat) (r p : Seeds X)
    (h : ∀ t b, (t,b) ∈ r → (Path (arc E) t v ↔ Path (arc F) t v))
    (e : ∀ t b, (t,b) ∈ p → ¬ Path (arc E) t v)
    (f : ∀ t b, (t,b) ∈ p → ¬ Path (arc F) t v) :
    (Wave.search E (p++r)).get v = (Wave.search F (p++r)).get v := by
  induction r generalizing p with
  | nil =>
    simp only [List.append_nil]
    suffices ∀ (A : Arcs), (∀ t b, (t,b) ∈ p → ¬ Path (arc A) t v) →
        (Wave.search A p).get v = none by rw [this _ e,this _ f]
    intro A k
    cases eq : (Wave.search A p).get v with
    | none => rfl
    | some a =>
      obtain ⟨s,m,w⟩ := search_sound eq
      exact (k s a m w).elim
  | cons z r ih =>
    obtain ⟨s,a⟩ := z
    have g := h s a (List.mem_cons_self ..)
    by_cases m : Path (arc E) s v
    · rw [first_source E p r s v a e m, first_source F p r s v a f (g.mp m)]
    rw [show p ++ (s,a)::r = (p ++ [(s,a)]) ++ r by simp]
    refine ih _ (fun t b w => h t b (List.mem_cons_of_mem _ w)) ?_ ?_
    · intro t b w
      rcases List.mem_append.mp w with w|w
      · exact e t b w
      cases List.mem_singleton.mp w; exact m
    intro t b w
    rcases List.mem_append.mp w with w|w
    · exact f t b w
    cases List.mem_singleton.mp w; exact mt g.mpr m

end Reach.Replay
