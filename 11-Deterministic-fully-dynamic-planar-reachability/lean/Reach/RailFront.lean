module
public import Reach.RailCrowd

@[expose] public section

/-! Only the children of heavy nodes and the top class have to be considered. Filtering this list defines the query frontier. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
variable {B : List Nat} {x y z : Nat}

def candidates (S T a b h B k) :=
  if k = h then ids S T k else
    uniques ((heavy S T a b (k+1) B).flatMap (children S T (k+1)))
def front (S T a b h B k) :=
  (candidates S T a b h B k).filter fun i => test S T B a b k i
def countCap (S R a b B) := 2 * limit S R a b B + 1

theorem front_iff : i ∈ front S T a b h B k ↔
    i ∈ candidates S T a b h B k ∧ light S T B a b k i := by
  rw [front,List.mem_filter,test_true]

theorem front_nd (S T a b h B k) : (front S T a b h B k).Nodup := by
  apply List.Pairwise.filter
  unfold candidates
  split
  · exact node_nd ..
  exact unique_nodup _

namespace Ready
variable (q : Ready S T R)
include q

theorem root_size (s : S.length ≤ n) : (ids S T (depth n)).length ≤ 1 := by
  let w := Classical.choice q
  obtain ⟨x,_⟩ := w.g.surface.vertices.root
  apply Same.smaller (r:=[idAt w.v S T (depth n) x]) (node_nd ..)
  intro i l
  obtain ⟨y,rfl⟩ := w.g.key.mp l
  exact List.mem_singleton.mpr (w.g.tower.top s y x)

theorem comes (l : i ∈ candidates S T a b h B k) :
    present S T k i := by
  unfold candidates at l
  split at l
  · exact l
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp (unique_mem.mp l)
  exact q.valid m

theorem top_candidates (z : Legal S T B) (s : (ids S T h).length ≤ 1) (a b k) :
    (candidates S T a b h B k).length ≤ countCap S R a b B := by
  unfold candidates
  split
  · rename_i eq; rw [eq]
    exact Nat.le_trans s (Nat.le_add_left ..)
  refine Nat.le_trans (unique_le _) (Nat.le_trans (Contours.flat_bound _ _ 2 ?_)
    (Nat.le_succ_of_le (Nat.mul_le_mul_left _ (q.heavy_le ..))))
  exact fun _ e => q.small ((q.heavy_iff z k).mp e).1

theorem front_bound (z : Legal S T B) (s : (ids S T h).length ≤ 1) (a b k) :
    (front S T a b h B k).length ≤ countCap S R a b B :=
  Nat.le_trans (List.length_filter_le ..) (q.top_candidates z s ..)

theorem front_border (z : Legal S T B) (s : (ids S T h).length ≤ 1) (a b k) :
    tally (border S T k) (front S T a b h B k) ≤
      available S R + countCap S R a b B * (baseFee R+1) :=
  Nat.le_trans (border_total (q.charges k (front_nd ..)) (fun _ t =>
    q.borders (q.comes (front_iff.mp t).1)))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (q.front_bound z s ..)) _)
end Ready

end
end Reach.Rails
