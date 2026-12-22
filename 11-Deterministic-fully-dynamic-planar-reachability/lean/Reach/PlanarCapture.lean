module
public import Reach.PlanarWitness

@[expose] public section

/-! Count precisely the selected edge list, independently of unused graph labels or unused branches. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}
variable {n : Nat} {J : List (Fin n × Fin n)} {G : Rel (Fin n)}
  {f : V → Fin n} {M : Fin n → PredV V} {z : Fin n × Fin n → E}
  {s t : Fin n × Fin n}

namespace Selected
variable (w : Selected p L J f M z) (h : Pattern G J r)
include w h

theorem proper (m : e ∈ J.map z) : f (p e).1 ≠ f (p e).2 := by
  obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
  have u := h.ordered t k
  change ((relabel p f) (z t)).1 ≠ ((relabel p f) (z t)).2
  rcases w.ends k with v|v <;> rw [v] <;> simp only <;> omega

theorem blocks : Blocks p L (J.map z) f M := by
  refine ⟨w.inside,w.sets,?_,?_,?_,fun _ m => w.proper h m⟩
  · intro e m
    obtain ⟨t,l,rfl⟩ := List.mem_map.mp m
    exact w.member l
  · intro e m
    obtain ⟨t,l,rfl⟩ := List.mem_map.mp m
    exact (w.choice t l).1
  apply Tape.map_nd h.once
  intro a m b n e
  exact w.match_ends h n m (by rw [e]; exact .inl rfl)

theorem girth : Girth (relabel p f) (J.map z) r := by
  refine ⟨fun _ m => w.proper h m,?_,?_⟩
  · intro a m b n k
    obtain ⟨t,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,j,rfl⟩ := List.mem_map.mp n
    rw [w.match_ends h l j k]
  rcases h.mark with v|⟨v,c,m⟩
  · exact .inl v
  refine .inr ⟨v,c,fun e t => ?_⟩
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp t
  exact (delta_pair (w.ends j) c).trans (m a j)

end Selected

theorem Pattern.impossible [DecidableEq E] [DecidableEq V] [DecidableEq F]
    (h : Pattern G J r) (s : Sphere p d L U W) (edge : Nonempty E)
    {D : List (Fin n)} (u : Universe D) (k : D.length ≤ J.length)
    (t : 2*J.length < r*(J.length + 2 - D.length)) : ¬ Wagner.minor G (whole p L) := by
  intro m
  obtain ⟨i,_⟩ := u.root
  obtain ⟨e⟩ := edge
  obtain ⟨f,M,z,w⟩ := h.select i e m
  have q := (w.blocks h).estimate s u (w.girth h) (by rwa [List.length_map])
  rw [List.length_map] at q
  exact Nat.not_le.mpr t q

end Reach.Planarity
