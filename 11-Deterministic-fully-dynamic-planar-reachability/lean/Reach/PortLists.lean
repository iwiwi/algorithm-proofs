module
public import Reach.Frame

@[expose] public section

/-! Finite lists of exactly the retained rim links and central
faces and of their complements. -/
namespace Reach.Ports
open Flux Tape
variable {X Y : Type} {U : List X} {K : List Y}

def sums (U : List X) (K : List Y) : List (X ⊕ Y) := U.map Sum.inl ++ K.map Sum.inr

theorem sums_nd (u : U.Nodup) (l : K.Nodup) : (sums U K).Nodup := by
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · exact map_nd u (fun _ _ _ _ h => Sum.inl.inj h)
  · exact map_nd l (fun _ _ _ _ h => Sum.inr.inj h)
  intro x l y r
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
  exact fun h => nomatch h

theorem sums_all (u : ∀ v, v ∈ U) (l : ∀ x, x ∈ K) (z : X ⊕ Y) : z ∈ sums U K := by
  cases z <;> simp [sums,u,l]

theorem sums_size (U : List X) (K : List Y) : (sums U K).length = U.length + K.length := by
  simp [sums]

open Classical in
noncomputable def take (P : X → Prop) (U : List X) :=
  (U.filter fun x => decide (P x)).attachWith P
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

open Classical in
noncomputable def drop (P : X → Prop) (U : List X) :=
  U.filter fun x => decide (¬P x)

theorem take_nd (u : U.Nodup) (P : X → Prop) : (take P U).Nodup := by
  apply unmap (j := Subtype.val)
  unfold take
  change (List.unattach _).Nodup
  rw [List.unattach_attachWith]
  exact u.sublist List.filter_sublist

theorem take_all (u : ∀ x, x ∈ U) (P : X → Prop) (x : {a // P a}) : x ∈ take P U := by
  classical
  rw [take,List.mem_attachWith]
  exact List.mem_filter.mpr ⟨u _,decide_eq_true x.property⟩

theorem drop_in {P : X → Prop} {x} : x ∈ drop P U ↔ x ∈ U ∧ ¬P x := by
  classical
  simp [drop]

theorem take_size (P : X → Prop) (U : List X) :
    (take P U).length + (drop P U).length = U.length := by
  classical
  unfold take drop
  rw [List.length_attachWith]
  induction U with
  | nil => rfl
  | cons x l ih =>
    by_cases h : P x <;> simp [h] at ih ⊢ <;> omega

namespace Frame
variable {V E F : Type} (f : Frame V F E) {L : List E} {vs : List V} {fs : List F}

noncomputable def labels (L : List E) : List f.Edge := sums L (take f.keep (allDarts L))
noncomputable def faces (vs : List V) (fs : List F) : List f.Face := sums fs (take f.big vs)

theorem labels_nd (nd : L.Nodup) : (f.labels L).Nodup :=
  sums_nd nd (take_nd (Thirds.darts_unique nd) _)

theorem labels_all (all : ∀ e, e ∈ L) (z : f.Edge) : z ∈ f.labels L :=
  sums_all all (take_all (all_slots all) _) z

theorem faces_all (u : Universe vs) (w : Universe fs) : Universe (f.faces vs fs) := by
  have a := sums_all w.all (take_all u.all f.big)
  obtain ⟨v,_⟩ := w.root
  exact ⟨sums_nd w.unique (take_nd u.unique _),a,⟨_,a (.inl v)⟩⟩

end Frame
end Reach.Ports
