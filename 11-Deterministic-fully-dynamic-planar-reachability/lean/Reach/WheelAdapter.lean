module
public import Reach.WheelFinite

@[expose] public section

/-! Interface to the static embedding algorithm. The input list may contain both copies of a symmetric arc. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
open Wagner Model
variable {G : Rel Nat} {A : Wave.Arcs} {T : Tree DF.Call}


structure Adapter [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (f : Frame V F E) (v : V → Nat) (L : List E) (U : List V) (W : List F)
    (A : Wave.Arcs) (T : Tree DF.Call) : Prop where
  sphere : Sphere f.p f.d L U W
  all : ∀ e, e ∈ L
  root : Nonempty E
  simple : Simple f.p
  vertex : Inject v
  exact_rank : ∀ x, f.rank x = DF.addr (code v f x)
  turns : ∀ x, readNext T (code v f x) = code v f (f.r x)
  image : ∀ a, a ∈ A ↔ ∃ x, code v f x = a

variable {v : V → Nat} [DecidableEq V] [DecidableEq F] [DecidableEq E]
namespace Adapter
variable (g : Adapter f v L U W A T)
include g

theorem translate (x : Dart E) : writes T (code v f x) = needle f x := by
  rw [writes,g.turns,needle,g.exact_rank,g.exact_rank,g.exact_rank,swap]

theorem written : Written f (needles T A) := by
  intro a
  constructor
  · intro m
    obtain ⟨k,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,rfl⟩ := (g.image _).mp l
    exact ⟨_,(g.translate x).symm⟩
  rintro ⟨x,rfl⟩
  exact List.mem_map.mpr ⟨_,(g.image _).mpr ⟨x,rfl⟩,g.translate x⟩

theorem exact (pos : 0 < R) :
    let z := start (needles T A) R
    Foil.Table f.ends f.rot (Wheel.label f) f.rank (name f) z.1 ∧
    Foil.Planted f.ends (f.labels L) (Wheel.label f) z.2 R z.1.length :=
  ⟨g.written.table,g.written.tree g.sphere g.all g.root pos⟩

theorem directed (x : Dart E) : Wave.arc A (v (site f.p x)) (v (site f.p (twin x))) :=
  (g.image _).mpr ⟨x,rfl⟩

theorem vertex_image (i : Nat) : endAt (Wave.arc A) i ↔ ran v i := by
  constructor
  · rintro ⟨k,m⟩
    obtain ⟨x,e⟩ := (g.image _).mp m
    exact ⟨_,congrArg Prod.fst e⟩
  rintro ⟨u,rfl⟩
  obtain ⟨x,rfl⟩ := Naming.has_dart g.sphere.connected g.root u
  exact ⟨_,g.directed x⟩

end Adapter

end Reach.Wheel
