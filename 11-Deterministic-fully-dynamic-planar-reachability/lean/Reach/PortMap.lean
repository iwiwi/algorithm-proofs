module
public import Reach.Radials

@[expose] public section

/-! Every new central face has an edge to an old face. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

theorem old_faces (a : Full f.d L) (all : ∀ e, e ∈ L) (v w : F) :
    Path (whole f.side (f.labels L)) (.inl v) (.inl w) := by
  apply (a v w).map Sum.inl
  rintro x y ⟨e,m,g⟩
  exact .edge ⟨.inl e,f.labels_all all _,joins_map g Sum.inl⟩

theorem attach (a : Full f.p L) (all : ∀ e, e ∈ L) (root : Nonempty E) (s : f.Face) :
    ∃ v, Path (whole f.side (f.labels L)) s (.inl v) := by
  rcases s with v|⟨u,b⟩
  · exact ⟨_,.nil⟩
  obtain ⟨x,rfl⟩ := f.port_at a root u
  let t : f.Rim := ⟨x,f.kept ((f.big_at x).mp b)⟩
  refine ⟨site f.d (f.r x),.edge ⟨.inr t,f.labels_all all _,.inr ?_⟩⟩
  change (_,f.coreFace x) = _
  rw [f.core_big b]

theorem co_connected (a : Full f.p L) (b : Full f.d L) (all : ∀ e, e ∈ L)
    (root : Nonempty E) : Full f.side (f.labels L) := by
  intro s t
  obtain ⟨v,left⟩ := f.attach a all root s
  obtain ⟨w,right⟩ := f.attach a all root t
  exact (left.trans (f.old_faces b all v w)).trans (Flux.reverse right)

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem sphere (s : Sphere f.p f.d L U W) (all : ∀ e, e ∈ L) (root : Nonempty E) :
    Sphere f.ends f.side (f.labels L) (allDarts L) (f.faces U W) :=
  f.orders.sphere (ports_universe all s.labels root) (f.faces_all s.vertices s.faces)
    (f.labels_nd s.labels) (f.labels_all all) (f.connected s.connected all root)
    (f.co_connected s.connected s.dualConnected all root) (f.euler s.vertices all s.labels s.euler)

end Reach.Ports.Frame
