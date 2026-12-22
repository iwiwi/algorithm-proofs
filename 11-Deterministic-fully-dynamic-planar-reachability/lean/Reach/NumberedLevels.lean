module
public import Reach.NumberedGraph

@[expose] public section

/-! Transfer the numerical BFS distances and the selected residue class to any component with an edge. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}
variable {G : Items}
namespace Image
variable (c : Image d L v u G)
include c

omit c in
def dist (G : Items) (a : Nat) := Distance.bfs (erase G) [a]

theorem reaches (h : Full d L) (r x : V) :
    Distance.reached (dist G (v r)) (v x) :=
  Distance.walk (.head _) (c.path (h r x))

theorem levels (h : Full d L) (r : V) :
    Levels (whole d L) r (Distance.level (dist G (v r)) ∘ v) := by
  have a := c.reaches h r
  refine ⟨(Distance.root _ (.head _)).2,fun x t => c.one
    (List.mem_singleton.mp (Distance.starts (a x) t)),?_,?_⟩
  · intro x ne
    rcases Distance.origin (a x) with ⟨p,_⟩|⟨i,g,_,b⟩
    · exact False.elim (ne (c.one (List.mem_singleton.mp p)))
    obtain ⟨y,z,w,rfl,j⟩ := c.labels g
    have k := c.one j
    subst z
    exact ⟨y,symmetric _ _ _ _ w,b⟩
  exact fun x y e => (Distance.follows (a y) (c.edge (symmetric _ _ x y e))).2

omit c in
theorem bucket_count (T : Tree Nat) (v : V → Nat) (W : List V) (R i : Nat) :
    Remainder.count (Remainder.entries T R (W.map v)) i =
      (bucket W (Distance.level T ∘ v) R i).length := by
  rw [Remainder.count_eq]
  induction W with
  | nil => rfl
  | cons x W ih =>
    by_cases e : Distance.level T (v x) % R = i <;>
      simp [Remainder.entries,bucket,e] at ih ⊢ <;> exact ih

omit c in
theorem cheap (T : Tree Nat) (v : V → Nat) (W : List V) (p : 0 < R) :
    let i := Remainder.pick T R (W.map v)
    i < R ∧ R*(bucket W (Distance.level T ∘ v) R i).length ≤ W.length := by
  have m := Remainder.sparse T (W.map v) p
  rw [bucket_count,List.length_map] at m
  exact m

end Image

end Reach.Cotree
