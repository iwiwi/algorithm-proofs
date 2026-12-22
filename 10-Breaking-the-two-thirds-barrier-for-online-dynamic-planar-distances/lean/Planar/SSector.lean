module
public import Planar.SDistrict

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QCircuit.Layout Credit QPiece
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {A : I → Type} {d : ∀ i, Dict (A i)} {t : I → Nat}
    {a : I → District} {j : ∀ i, (a i).F} {p : ∀ i, (a i).Selection}
    {x y : ∀ i, (a i).V}

theorem Enum.estimate (b : G.Enum d) (q : ∀ i, A i → Nat)
    (s : (G.each d).Bound (fun i => q i.i i.x) (fun i => t i.i)) :
    G.Bound (fun i => (d i).size + Credit.total (q i) (d i).xs) t :=
  (Bound.constant b.few).add ((Bound.sum (A:=A) (L:=fun i => (d i).xs)
    (code:=fun i x => nat ((d i).key x)) (x:=q) (y:=fun i _ => t i) s).trans
      (Bound.repeated (A:=A) (L:=fun i => (d i).xs) b.few t))

theorem Enum.write (b : G.Enum d) (q : ∀ i, A i → Cell)
    (s : (G.each d).Paid (fun i => q i.i i.x) (fun i => t i.i)) :
    G.Paid (fun i => (d i).record (q i)) t :=
  (b.ro.build q (fun i _ => t i) s).weaken
    (Bound.repeated (A:=A) (L:=fun i => (d i).xs) b.few t)

structure Sector (G : Ctx I) (a : I → District) : Prop where
  atlas : G.OpenMap (fun i => (a i).d) (fun i => (a i).z^9)
  survey : G.Survey (p:=fun i => (a i).d.b.p) (fun i => (a i).d.b.a)
  search : G.Meets (fun i => (a i).d.b) (fun i => (a i).z^9)
  z : G.Idx (fun i => (a i).z)
  marks : G.Bound (fun i => (a i).d.b.p.marks) (fun i => (a i).z^8)
  cells : G.Bound (fun i => (a i).d.C.len) (fun i => (a i).z^2)

theorem Sector.pull (b : G.Sector a) (h : Access G H f) : H.Sector (fun j => a (f j)) :=
  ⟨b.atlas.pull h,b.survey.pull h,b.search.pull h,b.z.pull h,b.marks.pull h,b.cells.pull h⟩

theorem Sector.unit (b : G.Sector a) : G.UnitSize (fun i => (a i).z) :=
  ⟨fun i => (a i).pos,b.z.2⟩

theorem Sector.faces (b : G.Sector a) :
    G.Enum (A:=fun i => (a i).F) (fun i => (a i).faces) :=
  ⟨⟨b.survey.face.map (T:=fun i => (a i).F) (fun _ => Subtype.val),
    b.survey.holes.same (fun i => (a i).faces_seq.symm)⟩,
    b.survey.small.le (fun _ => Nat.le_of_eq (List.length_attach))⟩

theorem Sector.core (b : G.Sector a) : G.Paid (fun i => (a i).core) (fun i => (a i).z^9) :=
  (b.atlas.family.bundle b.atlas.bound).pair (b.atlas.family.layout.weaken b.atlas.bound)

structure Tables (G : Ctx I) (a : I → District) : Prop where
  zone : G.Sector a
  data : G.Fast (fun i => (a i).core)

theorem Tables.pull (b : G.Tables a) (h : Access G H f) : H.Tables (fun j => a (f j)) :=
  ⟨b.zone.pull h,b.data.pull h⟩

theorem Tables.depot (b : G.Tables a) : G.Depot (fun i => (a i).d) :=
  ⟨⟨b.zone.atlas.family,b.data.left⟩,b.zone.atlas.ceiling,b.data.right⟩

abbrev HoleAt (G : Ctx I) (a : I → District) (j : ∀ i, (a i).F) :=
  G.Idx (fun i => (a i).faces.key (j i))

theorem Sector.groups (b : G.Sector a) (j : ∀ i, (a i).F) :
    G.Bound (fun i => ((a i).shore (j i)).g) (fun i => (a i).z^2) :=
  b.unit.divide (u:=6) (b.marks.add (Bound.le G (b.unit.le 6 8 (by decide))))
    (fun i => (a i).scale _)

theorem Tables.shore (b : G.Tables a) (m : G.HoleAt a j) :
    G.Coast (fun i => (a i).shore (j i)) :=
  ⟨b.zone.atlas,b.zone.survey,b.zone.search,b.data.left,b.zone.z,m,b.zone.groups _⟩

theorem Tables.rows (b : G.Tables a) :
    G.Paid (fun i => (a i).records (a i).start) (fun i => (a i).z^17) := by
  have k := b.zone.faces
  have u := b.pull k.access
  have v := u.shore (j:=fun l => l.x) k.idx
  have t := v.start u.depot
  apply k.write (t:=fun i => (a i).z^17) (fun i j => ((a i).shore j).state ((a i).start j))
  exact t

theorem Tables.start (b : G.Tables a) :
    G.Paid (fun i => (a i).store (a i).start) (fun i => (a i).z^17) :=
  (b.data.paid _).pair b.rows

theorem Sector.start (b : G.Sector a) :
    G.Paid (fun i => (a i).store (a i).start) (fun i => (a i).z^17) := by
  apply (b.unit.pad b.core (by decide : 9 ≤ 17)).bind
  exact Tables.start ⟨b.pull (Access.refl _).ext,G.localVal _⟩

structure Archive (G : Ctx I) (a : I → District) (p : ∀ i, (a i).Selection) : Prop where
  zone : G.Sector a
  data : G.Fast (fun i => (a i).store (p i))

theorem Archive.pull (b : G.Archive a p) (h : Access G H f) :
    H.Archive (fun j => a (f j)) (fun j => p (f j)) :=
  ⟨b.zone.pull h,b.data.pull h⟩

theorem Archive.tables (b : G.Archive a p) : G.Tables a := ⟨b.zone,b.data.left⟩

theorem Archive.file (b : G.Archive a p) (m : G.HoleAt a j) :
    G.Filed (fun i => (a i).shore (j i)) (fun i => p i (j i)) :=
  ⟨b.tables.shore (j:=j) m,(b.data.right.get m).same (fun i => (a i).faces.read _ (j i))⟩

theorem Archive.read (b : G.Archive a p) (n : G.Named (fun i => (a i).d) x)
    (h : ∀ i, (a i).d.b.p.active (x i)) (m : G.Named (fun i => (a i).d) y)
    (q : ∀ i, (a i).d.plain (y i)) :
    G.Idx (fun i => (a i).d.b.cost (x i) (y i)) := by
  let j i : (a i).F := ⟨_,((a i).d.b.a.place (x i) (h i)).1⟩
  have w := b.zone.survey.locate (x:=x) (Access.refl _) h n
  have v := @Filed.look I G (fun i => (a i).shore (j i)) (fun i => p i (j i))
    (fun i => (a i).d.b.a.pos (x i)) y (b.file (j:=j) w.1) w.2
    (fun i => ((a i).d.b.a.place (x i) (h i)).2.1) m q
  exact v.same (fun i => congrArg (fun u => (a i).d.b.cost u (y i))
    ((a i).d.b.a.place (x i) (h i)).2.2)

end Planar.SCPU.Ctx
