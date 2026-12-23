module

public import Diameter.Graded

@[expose] public section

namespace Diameter.Opening

open Planar.QCircuit Islands

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k W : Nat} {p : u.p.F} {o : Origin G} {H : X → Nat}
  {a : Atlas u} {r : Gallery u face n}

def raw (u : Patch G) : Edge u → Y
  | .inl y => y
  | .inr d => G.rev (u.dart d)

theorem sameHead (a : Atlas u) (d : Edge u) :
    project u (a.model.vertex d) = G.vertex (raw u d) := by
  cases d with
  | inl y => exact a.maps _
  | inr e =>
    change G.vertex (u.dart (u.p.A.next e)) = G.vertex (G.rev (u.dart e))
    rw [←u.sits.head,Layout.next_vertex u.p.G.toValid,Layout.End,u.sits.head,u.sits.rev]

theorem sameTail (a : Atlas u) (S : G.Valid face) (d : Edge u) :
    project u (a.model.End d) = G.End (raw u d) := by
  cases d with
  | inl y => exact a.finish _
  | inr e =>
    change project u (a.slot (u.dart e)) = G.vertex (G.rev (G.rev (u.dart e)))
    rw [S.dual,a.maps]

theorem samePrice (o : Origin G) (d : Edge u) : charge u o.w d = o.w (raw u d) := by
  cases d <;> rfl

def depth (r : Gallery u face n) (H : X → Nat) (x : r.V p) := H (project u x.val)

theorem slope (S : G.Valid face) (r : Gallery u face n) (q : Graded o W H) :
    Slope (r.map p) (r.edge o) (depth r H) W := by
  constructor
  · intro d
    change H (project u (r.a.model.End d.val)) ≤ H (project u (r.a.model.vertex d.val)) + 1
    rw [sameTail _ S,sameHead]
    exact q.rise _
  intro d
  change charge u o.w d.val ≤ (3*(H (project u (r.a.model.vertex d.val))+
    H (project u (r.a.model.End d.val))+1)*W : Nat)
  rw [samePrice,sameHead,sameTail _ S]
  exact q.cap _

theorem disk_near (S : G.Valid face) (r : Gallery u face n) (q : Graded o W H)
    (R : Rim u p) (i j : Port o u p) (ord : R.rank i ≤ R.rank j) :
    let g := R.rank j - R.rank i
    Near (r.graph o p) W (node r.parts.ok i) (node r.parts.ok j) (6*g*g) := by
  let L := R.listing r.parts.ok
  have nz : depth r H (L.point (R.rank i)) = 0 := by
    rw [show L = _ from rfl,R.point r.parts.ok]
    exact q.real _ i.property.2
  have e (t : Port o u p) : L.number (R.rank t) = R.rank t :=
    R.number r.parts.ok _ (R.small t)
  have z := (slope S r q (p:=p)).interval (r.parts.ok.valid _) L (R.small i) (R.small j)
    nz (by rw [e,e];exact ord)
  dsimp only at z
  rw [e,e] at z
  unfold L at z
  rw [R.point,R.point] at z
  exact z

theorem global_near (S : G.Valid face) (r : Gallery u face n)
    (q : Graded o W H) (ok : o.Exact)
    (R : Rim u p) (i j : Port o u p) (ord : R.rank i ≤ R.rank j) :
    let g := R.rank j - R.rank i
    Near o.original W (endpoint i) (endpoint j) (6*g*g) := by
  obtain ⟨⟨d,m,l⟩,⟨e,u,b⟩⟩ := disk_near S r q R i j ord
  obtain ⟨_,path,v⟩ := ok (endpoint i) (endpoint j) _ (projected S (Part.from_disk r.parts.ok m))
  obtain ⟨_,back,t⟩ := ok (endpoint j) (endpoint i) _ (projected S (Part.from_disk r.parts.ok u))
  exact ⟨⟨_,path,Int.le_trans v l⟩,⟨_,back,Int.le_trans t b⟩⟩

end Diameter.Opening
