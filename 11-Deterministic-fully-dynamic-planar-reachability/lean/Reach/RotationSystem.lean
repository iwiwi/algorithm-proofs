module
public import Reach.Recover

@[expose] public section

/-! Derive both systems of star tours from vertex orders, side
labels, connectivity and Euler equality. -/
namespace Reach.Tape
open Flux
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {L : List E} {U : List V} {W : List F}
    {x y : Dart E} {w : List (Dart E)}

theorem Orders.unchanged (o : Orders p d r) (path : Path (Step r) x y) :
    site p x = site p y := by
  induction path with
  | nil => rfl
  | @step a b _ h ih => exact ih.trans ((o.tail a).symm.trans (congrArg _ h))

theorem Orders.follows (o : Orders p d r) (line : Line r x y w) :
    Walk d (site d x) (site d y) (w.map Prod.fst) := by
  induction line with
  | stop => exact .nil _
  | @go a b _ _ ih =>
    exact .step (show joins d a.1 (site d a) (site d (r a)) by
      rw [o.face]; exact ends d _) ih

def blockAt [DecidableEq V] (p : Ends V E) (L : List E) (v : V) :=
  (allDarts L).filter (fun x => decide (site p x = v))

theorem block_star [DecidableEq V] (p : Ends V E) (L : List E) (v : V) :
    (blockAt p L v).map Prod.fst = star p v L := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    by_cases a : (p e).1 = v <;> by_cases b : (p e).2 = v <;>
      simp [blockAt,allDarts,star,site,a,b] at ih ⊢ <;> exact ih

variable [DecidableEq V]

theorem Orders.localRing (o : Orders p d r) (nd : L.Nodup) (all : ∀ e, e ∈ L)
    (g : Ring r x w) : w.Perm (blockAt p L (site p x)) := by
  apply tally g.once ((Thirds.darts_unique nd).sublist List.filter_sublist)
  intro y
  simp only [g.mem,List.mem_filter,all_slots all,true_and,decide_eq_true_eq]
  exact ⟨fun h => (o.unchanged h).symm,fun h => o.runs _ _ h.symm⟩

theorem Orders.tours (o : Orders p d r) (nd : L.Nodup) (all : ∀ e, e ∈ L)
    (root : Nonempty F) : Rotation p d L := by
  intro v
  by_cases h : ∃ x, site p x = v
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨w,g⟩ := exists_ring _ o.perm _ (all_slots all) x
    exact ⟨_,_,o.follows g.line,by rw [← block_star]; exact (o.localRing nd all g).map _⟩
  obtain ⟨f⟩ := root
  have nil : blockAt p L v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    exact h ⟨_,of_decide_eq_true (List.mem_filter.mp m).2⟩
  exact ⟨_,[],.nil f,by rw [← block_star,nil]; exact .refl _⟩

variable [DecidableEq E] [DecidableEq F]

theorem Orders.planar (o : Orders p d r) (u : Universe U) (f : Universe W)
    (nd : L.Nodup) (all : ∀ e, e ∈ L) (a : Full p L) (b : Full d L)
    (size : U.length + W.length = L.length + 2) : Plane p d L := by
  obtain ⟨z,_⟩ := f.root
  have rot := o.tours nd all ⟨z⟩
  obtain ⟨C,ord,sub,len⟩ := tree f b
  obtain ⟨B,part⟩ := take_labels (nodup ord) sub
  have h := complement_connected rot a part ⟨C,ord,rfl⟩
  obtain ⟨D,t,v,k⟩ := tree u h
  have q := part.length_eq
  rw [List.length_append] at q
  have per := exact_list (nodup t) v (by omega)
  exact ⟨nd,rot,Flux.names D,Flux.names C,(part.trans List.perm_append_comm).trans
    (per.append_right _),⟨_,t,rfl⟩,⟨_,ord,rfl⟩⟩

end Reach.Tape
