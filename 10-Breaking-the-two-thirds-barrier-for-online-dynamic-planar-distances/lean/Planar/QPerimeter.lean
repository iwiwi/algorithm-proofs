module
public import Planar.QWhole

@[expose] public section

namespace Planar.QCircuit
open Planar.QFace Planar.Target
variable {D F : Type} {f : D → D} {a : D → F} {x y z : D}

theorem offset_last (p : Along f x y) (e : f y = x) (t : Along f x z) :
    offset f x z ≤ offset f x y := by
  apply Nat.le_of_not_gt
  intro h
  have u := offset_fixed t (i:=offset f x y+1) h
  rw [visit,(offset_ok p).1,e,offset_start] at u
  omega

noncomputable def turnIndex (o : Orbits f a) (x y : D) (e : f y = x) :
    Index {d // a d = a x} (offset f x y + 1) := by
  have p : Along f x y := (o.iff _ _).mp (by rw [←o.fixed y,e])
  have h (d : {d // a d = a x}) := (o.iff _ _).mp d.property.symm
  exact ⟨fun d => ⟨offset f x d.val,Nat.lt_succ_of_le (offset_last p e (h d))⟩,
    fun i => ⟨visit f x i.val,((o.iff _ _).mpr (follows f x i.val)).symm⟩,
    fun d => Subtype.ext (offset_ok (h d)).1,
    fun i => Fin.ext (offset_fixed p (Nat.le_of_lt_succ i.isLt))⟩

end Planar.QCircuit

namespace Planar.QPiece.Piece
open Planar.QCircuit Planar.QCircuit.Layout Planar.QFace Planar.Credit Planar.Target
variable (p : Piece) (j : p.F)

noncomputable def rim := p.G.darts.count (fun d => p.face d = j)
noncomputable def beginAt := (p.G.regions.full j).choose

theorem begins : p.face (p.beginAt j) = j := (p.G.regions.full j).choose_spec

theorem last (x y : p.D) (s : p.face x = j) (e : p.A.next y = x) :
    p.rim j = offset p.A.next x y + 1 := by
  subst j
  exact (p.G.darts.subtype _).equal (turnIndex p.G.regions _ _ e)

theorem rim_pos : 0 < p.rim j := by
  obtain ⟨y,h⟩ := p.G.regions.onto (p.beginAt j)
  rw [p.last _ _ _ (p.begins j) h]
  omega

theorem offset_in {d : p.D} (u : p.face d = j) :
    offset p.A.next (p.beginAt j) d < p.rim j := by
  obtain ⟨y,h⟩ := p.G.regions.onto (p.beginAt j)
  rw [p.last _ _ _ (p.begins j) h]
  apply Nat.lt_succ_of_le
  exact offset_last ((p.G.regions.iff _ _).mp (by rw [←p.G.regions.fixed y,h])) h
    ((p.G.regions.iff _ _).mp ((p.begins j).trans u.symm))

theorem numbered {i} (u : i < p.rim j) :
    offset p.A.next (p.beginAt j) (visit p.A.next (p.beginAt j) i) = i := by
  obtain ⟨y,h⟩ := p.G.regions.onto (p.beginAt j)
  rw [p.last _ _ _ (p.begins j) h] at u
  exact offset_fixed ((p.G.regions.iff _ _).mp (by rw [←p.G.regions.fixed y,h]))
    (Nat.le_of_lt_succ u)

noncomputable def line : p.A.Listing p.face (p.rim j) where
  first := p.beginAt j
  atD := visit p.A.next (p.beginAt j)
  same i _ := (p.G.regions.iff _ _).mpr (follows ..)
  later t u l h := by rw [p.numbered j (Nat.lt_trans l h),p.numbered j h];exact l

theorem enumerates {d : p.D} (u : p.face d = j) :
    ∃ i < p.rim j, (p.line j).atD i = d :=
  ⟨_,p.offset_in j u,(offset_ok ((p.G.regions.iff _ _).mp ((p.begins j).trans u.symm))).1⟩

theorem marked (h : p.region.hole j) (i : Nat) :
    p.active ((p.line j).point i) := by
  refine ⟨(p.line j).atD i,rfl,?_⟩
  have eq : p.face (p.beginAt j) = p.face ((p.line j).atD i) :=
    (p.G.regions.iff _ _).mpr (follows ..)
  change p.region.hole _
  rwa [←eq,p.begins]

theorem sources {x : p.V} (s : p.active x) :
    ∃ j, p.region.hole j ∧ ∃ i < p.rim j, (p.line j).point i = x := by
  obtain ⟨d,rfl,h⟩ := s
  obtain ⟨i,b,e⟩ := p.enumerates (p.face d) (d:=d) rfl
  exact ⟨_,h,i,b,congrArg p.A.vertex e⟩

theorem combined :
    total p.rim (p.G.faces.select p.region.hole) = p.marks := by
  have t := p.G.darts.bins_mass _ (p.G.faces.distinct p.region.hole)
    p.region.port p.face (fun d o => (p.G.faces.mem _ _).mpr o)
  refine Eq.trans (total_congr _ _ _ ?_) t
  intro j h
  have sel := (p.G.faces.mem _ _).mp h
  exact p.G.darts.count_eq (fun d =>
    ⟨fun e => ⟨show p.region.hole (p.face d) by rwa [e],e⟩,fun e => e.2⟩)

end Planar.QPiece.Piece
