module
public import Planar.QSettle
public import Planar.QDimension

@[expose] public section

namespace Planar.QCircuit.Index
open Planar.Credit
variable {A : Type} {B : A → Type} {m : Nat} {f : A → Nat}

noncomputable def enumerate (L : List A) (u : L.Nodup) (all : ∀ x, x ∈ L) :
    Index A L.length := by
  have find (x : A) := List.mem_iff_get.mp (all x)
  exact ⟨fun x => (find x).choose,L.get,fun x => (find x).choose_spec,
    fun i => get_inj u (find (L.get i)).choose_spec⟩

variable (I : Index A m) (J : ∀ x : A, Index (B x) (f x))
def portion (x : A) : List (Sigma B) := (J x).list.map (Sigma.mk x)

theorem pieces (L : List A) {z : Sigma B} :
    z ∈ L.flatMap (portion J) ↔ z.fst ∈ L := by
  obtain ⟨x,y⟩ := z
  constructor
  · intro h
    obtain ⟨t,u,p⟩ := List.mem_flatMap.mp h
    obtain ⟨a,_,e⟩ := List.mem_map.mp p
    cases e
    exact u
  · exact fun u => List.mem_flatMap.mpr
      ⟨x,u,List.mem_map.mpr ⟨_,(J x).all y,rfl⟩⟩

theorem whole (L : List A) (u : L.Nodup) : (L.flatMap (portion J)).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x L ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp u
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨map_nodup (J x).unique (by intro a b e; cases e; rfl),ih nd,?_⟩
    rintro p hp q hq rfl
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
    exact fresh ((pieces J _).mp hq)

theorem length_sum (L : List A) : (L.flatMap (portion J)).length = total f L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    change ((J x).list.map (Sigma.mk x)).length + _ = f x + _
    rw [List.length_map,Index.length]

noncomputable def dependent : Index (Sigma B) (total f I.list) :=
  (enumerate _ (whole J _ I.unique) (fun x => (pieces J _).mpr (I.all x.fst))).cast (length_sum J _)

end Planar.QCircuit.Index

namespace Planar.QPiece.Division
open Planar.QCircuit Planar.QCircuit.Layout Planar.QStage
variable {p : Piece} {m g pad cap fee : Nat} (C : Division p)

abbrev Occurrence := Σ i : C.I, {x : C.V i // (C.child i).active x}
noncomputable def positions : Index C.Occurrence C.dimension :=
  C.idx.dependent (B:=fun i => {x : C.V i // (C.child i).active x})
    (fun i => (C.child i).G.vertices.subtype (C.child i).active)

def image (x : C.Occurrence) := (C.atChild x.1).v x.2.1

def noneShown (p : Piece) (_ : p.V) := False
abbrev Link := C.Arc (noneShown p)
def src (e : C.Link) : C.Occurrence := ⟨e.i,e.x,e.a.resolve_right (fun h => h)⟩
def dst (e : C.Link) : C.Occurrence := ⟨e.i,e.y,e.b.resolve_right (fun h => h)⟩

theorem shown (x : C.Occurrence) : C.visible (noneShown p) (C.image x) :=
  .inr ⟨_,_,rfl,x.2.2⟩

theorem appear {x : p.V} (s : C.visible (noneShown p) x) : ∃ u, C.image u = x := by
  obtain a|⟨i,y,e,h⟩ := s
  · exact False.elim a
  · exact ⟨⟨i,y,h⟩,e⟩

end Planar.QPiece.Division
