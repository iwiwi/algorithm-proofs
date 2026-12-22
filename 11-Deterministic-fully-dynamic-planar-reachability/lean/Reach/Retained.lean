module
public import Reach.Method

@[expose] public section

/-! Extend local order descriptions by the unchanged components.
The number of newly specified components is bounded independently
of their sizes. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}

theorem dom_port (c : Component n) (x) : c.dom (4*c.a x) = true :=
  tag_on.mpr ⟨_,rfl,rfl⟩

theorem clean_nd (s : clean H) : H.Nodup := by
  induction H with
  | nil => exact .nil
  | cons h H ih =>
    obtain ⟨e⟩ := h.c.root
    have t := dom_port h.c (e,false)
    exact List.nodup_cons.mpr ⟨fun m => s.1 _ t (all_ports m _ t),ih s.2⟩

theorem fresh_count (s : clean H) (sub : ∀ h, h ∈ H → h ∉ G → h ∈ F) :
    introducedAll G H ≤ F.length := by
  classical
  induction H generalizing F with
  | nil => exact Nat.zero_le _
  | cons h H ih =>
    rw [introducedAll,List.map_cons,List.sum_cons,introduced]
    split
    · rw [Nat.zero_add]; exact ih s.2 (fun _ m => sub _ (.tail _ m))
    rename_i d
    have l := sub _ (.head _) d
    have z := List.length_erase_of_mem l
    have t := ih (F:=F.erase h) s.2 (by
      intro g m r
      have u : g ≠ h := fun e => (List.nodup_cons.mp (clean_nd s)).1 (e ▸ m)
      exact (List.mem_erase_of_ne u).mpr (sub g (.tail _ m) r))
    have := List.length_pos_of_mem l
    unfold introducedAll at t
    omega

theorem identity_change (c : Component n) (D : PredV Nat) : changesAt c c D := by
  refine ⟨fun _ => false,fun _ _ _ => rfl,?_⟩
  intro v w m _
  obtain rfl := c.inject m
  refine ⟨rfl,?_,?_⟩
  · intro x _
    exact ⟨x,c.f.rot x,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  exact fun y e => ⟨y,e,rfl⟩

theorem disjoint_change (d : clean G) (u : g ∈ G) (v : h ∈ G) (D : PredV Nat) :
    changesAt g.c h.c D := by
  by_cases f : g = h
  · subst g; exact identity_change _ _
  refine ⟨fun _ => false,fun _ _ _ => rfl,?_⟩
  intro x y e _
  have c := dom_port g.c x
  rw [e] at c
  exact (separate d u v f _ c (dom_port h.c _)).elim

theorem changesAt.more (l : changesAt c d D) (u : ∀ x, D x → R x) : changesAt c d R := by
  obtain ⟨t,h⟩ := l
  exact ⟨t,fun e a b => h.edges _ (fun x => a (u _ x)) (fun x => b (u _ x)),
    fun v w z g => h.compare _ _ z (fun x => g (u _ x))⟩

theorem extend_change (l : clean G) (r : clean H)
    (d : ∀ g, g ∈ G → g ∉ H → ∀ h, h ∈ H → h ∉ G → changesAt g.c h.c D) :
    changesTo G H D := by
  intro g m h n
  by_cases q : g ∈ H
  · exact disjoint_change r q n _
  by_cases f : h ∈ G
  · exact disjoint_change l m f _
  exact d g m q h n f

theorem extend_coverage (d : ∀ g, g ∈ G → g ∉ H → ∀ x, ¬D (g.c.a x) →
    ∃ h, h ∈ H ∧ ∃ y, g.c.a x = h.c.a y) : stillPresent G H D := by
  intro g m x o
  by_cases q : g ∈ H
  · exact ⟨_,q,x,rfl⟩
  exact d _ m q _ o

end Reach.Pairs
