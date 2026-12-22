module
public import Reach.ReadDarts

@[expose] public section

/-! The adjoint order of the sphere makes the numerical face labels into a faithful image of the entire dual. -/
namespace Reach.Foil
open Flux Tape Alg RingCode
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {L : List E} {U : List V} {W : List F} {u : E → Nat} {v : V → Nat} {f : F → Nat}
  {j : Dart E → Nat} {x y : Dart E} {R : Nat}
variable [DecidableEq V] [DecidableEq F] [DecidableEq E] [Inhabited E] {S : Sheet}
namespace Table
variable (h : Table p r u v j S)
  (s : Sphere p d L U W) (o : Orders p d r) (all : ∀ e, e ∈ L)
include h

include s o all in
theorem dual_names :
    ∃ f : F → Nat, Inject f ∧ ∀ x, DF.owner (labels S) (j x) = f (site d x) := by
  have t := o.adjoint s.plane all s.connected
  exact h.action.names ⟨t.tail,Naming.has_dart s.dualConnected ⟨default⟩,t.runs⟩

omit [DecidableEq V] [DecidableEq F] [DecidableEq E] [Inhabited E] in
include all in
theorem image (k : Inject f) (w : ∀ x, DF.owner (labels S) (j x) = f (site d x)) :
    Cotree.Image d L f u (graph S) := by
  refine ⟨k,h.edge,?_⟩
  intro a
  have l (x) : dual (labels S) (form p r u v j x) =
      (f (site d x), f (site d (twin x)),u x.1) :=
    Prod.ext (w _) (Prod.ext (w _) rfl)
  constructor
  · intro m
    obtain ⟨b,z,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,rfl⟩ := (h.rows _).mp z
    exact ⟨_,_,_,all _,ends d x,(l x).symm⟩
  rintro ⟨a,b,e,k,t,rfl⟩
  obtain ⟨x,eq,rfl,rfl⟩ := as_slot t
  exact List.mem_map.mpr ⟨_,h.row x,by rw [l,eq]⟩

omit [DecidableEq E] in
include s in
theorem face_ids (k : Inject f) (w : ∀ x, DF.owner (labels S) (j x) = f (site d x)) :
    ∃ A, Universe A ∧ faces (graph S) = A.map f := by
  apply enumeration k _ (d default).1
  intro i
  rw [graph,List.map_map]
  constructor
  · intro m
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,rfl⟩ := (h.rows _).mp b
    exact ⟨_,(w x).symm⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := Naming.has_dart s.dualConnected ⟨default⟩ y
  exact List.mem_map.mpr ⟨_,h.row x,w x⟩

include s o all in
theorem classified (cub : Cubic p L) (pos : 0 < R) :
    ∃ f B a l st, Decrement.Valid d L B a l R st ∧ (∀ b, ¬st.X b) ∧ R*B.length ≤ W.length ∧
      Cotree.realizes d L B f u st (flag S R) ∧
      ∀ x, DF.owner (labels S) (j x) = f (site d x) := by
  obtain ⟨f,k,w⟩ := h.dual_names s o all
  obtain ⟨A,t,e⟩ := h.face_ids s k w
  obtain ⟨a,y⟩ := front t f
  obtain ⟨B,l,st,z,k,m,i⟩ :=
    Cotree.construct (relist s s.vertices t) (h.image all k w) cub a pos
  exact ⟨f,B,a,l,st,z,k,by rw [full_size s.faces t]; exact m,by rw [flag,mark,e,y]; exact i,w⟩
end Table

end Reach.Foil
