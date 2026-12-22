module
public import Reach.PollMask

@[expose] public section

/-! Finding all changes takes two endpoint lookups and one test for the directed pair in the initial support. A command needs at most three starting positions for repair. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Flux Tape Thirds
variable {c : Apex.Shape g} {D : Rails.Bank} {Z : Rails.Overlay}

def spare (g : Source) (u : Cmd) :=
  if Brush.marks (stamp (Apex.augmented g)) (key u.2) then [DF.addr u.2] else []
def starts (g : Source) (u : Cmd) := two g u ++ spare g u

theorem starts_length (g u) : (starts g u).length ≤ 3 := by
  unfold starts spare; split <;> simp [two]

theorem Valid.tail (t : Valid g (u::L)) : Valid g L :=
  fun _ m => t _ (List.mem_cons_of_mem _ m)

theorem starts_live (p : 0 < R) (t : Valid g (u::L)) :
    Rails.Legal (Apex.rows g) (Apex.marks g R) (starts g u) := by
  intro i m
  rcases List.mem_append.mp m with s|s
  · exact pins_live p t _ ((pins_cons ..).symm ▸ List.mem_append_left _ s)
  unfold spare at s
  split at s
  · rename_i h
    obtain rfl := List.mem_singleton.mp s
    exact label_live p (stamp_eq.mp (Brush.marked.mp h))
  cases s

theorem added (m : u.2 ∈ Apex.augmented g) : DF.addr u.2 ∈ starts g u := by
  rw [starts,spare,ite_eq_left (Brush.marked.mpr (stamp_eq.mpr m))]
  exact List.mem_append_right _ (.head _)

theorem base_direction (c : Apex.Shape g) (L : List Cmd) (w : Dart c.f.Edge)
    (h : c.f.rank (site c.f.ends w) ∉ starts g u) :
    mask g L (pair 2 (Wheel.name c.f w)) = mask g (u::L) (pair 2 (Wheel.name c.f w)) := by
  apply Bool.eq_iff_iff.mpr
  rw [central,central]
  rcases c.f.darts w with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · change allowed c L z = true ↔ allowed c (u::L) z = true
    rw [direction,direction,still,still,struck_cons]
    have d : ¬ affects u (Wheel.code c.v c.f z) := by
      intro m
      apply h
      rw [c.f.site_rad,c.proof.exact_rank,←m.2]
      exact added ((c.proof.image _).mpr ⟨z,m.2.symm⟩)
    unfold Wheel.code at d
    exact and_congr_right fun _ => not_congr (or_iff_right d).symm
  · exact Iff.rfl
  exact Iff.rfl

theorem changed (p : 0 < R) (t : Valid g (u::L)) :
    Rails.Change (Apex.rows g) (Apex.marks g R) (mask g L) (mask g (u::L))
      (pins g L) (pins g (u::L)) (starts g u) := by
  refine ⟨pins_live p t.tail,starts_live p t,
    ⟨_,List.subset_append_left _ _,pins_cons ..⟩,?_⟩
  obtain ⟨c⟩ := Apex.component g
  intro f m k
  obtain ⟨w,rfl⟩ := ((Apex.table c).rows _).mp m
  refine ⟨?_,?_,base_direction c L w k⟩ <;>
    exact (by_default _ (by simp [pair_iff])).trans (by_default _ (by simp [pair_iff])).symm

end
end Reach.Poll
