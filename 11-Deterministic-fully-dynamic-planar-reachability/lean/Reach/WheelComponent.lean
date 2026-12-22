module
public import Reach.WheelAdapter

@[expose] public section

/-! Existence of the exact component certificate for every represented DFS drawing. The actual program uses just the list and dictionary. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
open Wagner Model
variable {G : Rel Nat} {A : Wave.Arcs} {T : Tree DF.Call}


structure Component (A : Wave.Arcs) (T : Tree DF.Call) : Type 1 where
  V : Type
  E : Type
  F : Type
  [dv : DecidableEq V]
  [de : DecidableEq E]
  [df : DecidableEq F]
  f : Frame V F E
  v : V → Nat
  L : List E
  U : List V
  W : List F
  proof : Adapter f v L U W A T
attribute [instance] Component.dv Component.de Component.df

theorem build (d : Drawing (restricted (Wave.arc A) n)) (b : inside (Wave.arc A) n)
    (k : describes T d) : Nonempty (Component A T) := by
  classical
  obtain ⟨r,o,m⟩ := Rotation.read_orders d
  obtain ⟨x⟩ := d.dart
  letI : Nonempty (Labels d.p) := ⟨Wagner.label _ x⟩
  letI : Nonempty (Labels d.region) := ⟨Wagner.label _ x⟩
  let key := fun z => toKey (Rotation.ray d (d.read z))
  have uq : Inject key := fun {_ _} e => d.read_inj (Rotation.ray_inj d (key_inj e))
  let f : Frame (Labels d.p) (Labels d.region) d.Ed :=
    ⟨_,_,r,o,fun z => Classical.choose (Ports.before o z),
      fun z => Classical.choose_spec (Ports.before o z),
      fun z => DF.addr (key z),fun {_ _} e => uq (addr_inj e)⟩
  let v := fun a : Labels d.p => a.val.val
  have eq (z : Dart d.Ed) : code v f z = key z := by
    change ((site (d.ends d.p) z).val.val,(site (d.ends d.p) (twin z)).val.val) = _
    rw [d.endpoint,d.endpoint,d.read_twin]; rfl
  refine ⟨⟨_,_,_,f,v,enum _,enum _,enum _,⟨o.sphere (listing_all _) (listing_all _) (unique _) all
    d.connected_primal d.connected_dual d.euler,all,d.ed_live,d.proper,
    fun {_ _} e => Wagner.label_inj (Fin.ext e),?_,?_,?_⟩⟩⟩
  · intro z; rw [eq]
  · intro z
    rw [eq,eq]
    change readNext T (key z) = key (r z)
    unfold readNext key
    rw [m,k]; rfl
  intro a
  constructor
  · intro h
    have j := b a.1 a.2 h
    have w : restricted (Wave.arc A) n ⟨a.1,j.1⟩ ⟨a.2,j.2⟩ := h
    obtain ⟨i,_,t,u⟩ := (d.joins _ _).mp w
    obtain ⟨z,rfl⟩ := d.read_onto i
    exact ⟨z,(eq z).trans (Prod.ext (congrArg Fin.val t) (congrArg Fin.val u))⟩
  rintro ⟨z,rfl⟩
  rw [eq]
  exact d.edge (d.read z)

theorem realize (d : Drawing (Wave.arc A)) (b : inside (Wave.arc A) n)
    (k : DF.presentDrawing T d) : Nonempty (Component A T) := by
  obtain ⟨d,g⟩ := restrict d b k
  exact build d b g

end Reach.Wheel
