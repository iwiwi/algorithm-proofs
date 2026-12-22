module
public import Planar.SSection

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical

def Dict.names {A : Type} (d : Dict A) := seq (fun x => nat (d.key x)) d.xs

structure Board.Cap (b : Board) (h m : Nat) : Prop where
  vol : b.p.h ≤ h
  v : ∀ x, b.v.key x ≤ m
  d : ∀ x, b.d.key x ≤ m
  f : ∀ x, b.f.key x ≤ m

theorem Board.Cap.sub {b : Board} {P : b.p.region.Tile → Prop} {h m}
    (a : b.Cap h m) (w : b.p.Bonded P) : (b.sub w).Cap h m :=
  ⟨Nat.le_trans (b.p.G.darts.bound _) a.vol,fun x => a.v x.val,fun x => a.d x.val,
    fun x => a.d (((b.net.sub (b.p.region.side w)).d.rep (b.p.region.side w).label
      (b.net.sub (b.p.region.side w)).ok.regions.full x).val)⟩

noncomputable def Board.store (b : Board) :=
  pair b.v.names (pair b.d.names (pair b.f.names (pair (b.d.record b.net.data)
    (b.f.record (fun x => bit (decide (b.p.region.hole x)))))))

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Board}
  {h m : I → Nat} {A : I → Type} {d : ∀ i, Dict (A i)}

theorem Enum.fromNames (s : G.Fast (fun i => (d i).names)) (v : G.Small h)
    (c : G.Count m) (u : ∀ i, (d i).size ≤ h i)
    (l : ∀ i x, (d i).key x ≤ m i) : G.Enum d := ⟨⟨⟨_,c,l⟩,s⟩,v.le u⟩

theorem Enum.names (u : G.Enum d) : G.Fast (fun i => (d i).names) := u.ro.list

theorem Ribbon.store (a : G.Ribbon b) : G.Fast (fun i => (b i).store) :=
  a.net.v.names.pair (a.net.d.names.pair (a.net.f.names.pair
    ((a.net.data.tab a.net.d).pair
      (a.net.f.tab _ (a.hole.each a.net.f).asFast))))

theorem Ribbon.restore (s : G.Fast (fun i => (b i).store)) (v : G.Small h)
    (c : G.Count m) (u : ∀ i, (b i).Cap (h i) (m i)) : G.Ribbon b := by
  have x : G.Enum (fun i => (b i).v) := Enum.fromNames s.left v c
    (by intro i;rw [(b i).v.card (b i).p.G.vertices];exact Nat.le_trans (b i).p.vertices (u i).vol)
    (fun i => (u i).v)
  have y : G.Enum (fun i => (b i).d) := Enum.fromNames s.right.left v c
    (by intro i;rw [(b i).d.card (b i).p.G.darts];exact (u i).vol)
    (fun i => (u i).d)
  have z : G.Enum (fun i => (b i).f) := Enum.fromNames s.right.right.left v c
    (by intro i;rw [(b i).f.card (b i).p.G.faces];exact Nat.le_trans (b i).p.faces (u i).vol)
    (fun i => (u i).f)
  refine ⟨Network.form x y z (ReadAt.fromTab s.right.right.right.left),?_⟩
  exact ReadAt.fromTab (d:=fun i => (b i).f)
    (u:=fun i x => bit (decide ((b i).p.region.hole x))) s.right.right.right.right

theorem Ribbon.cap (a : G.Ribbon b) :
    ∃ m, G.Count m ∧ ∀ i, (b i).Cap (b i).p.h (m i) := by
  obtain ⟨x,u,l⟩ := a.net.v.codes
  obtain ⟨y,v,k⟩ := a.net.d.codes
  obtain ⟨z,w,p⟩ := a.net.f.codes
  refine ⟨_,(u.add v).add w,fun i => ⟨Nat.le_refl _,?_,?_,?_⟩⟩
  · exact fun a => Nat.le_trans (l _ a) (by omega)
  · exact fun a => Nat.le_trans (k _ a) (by omega)
  · exact fun a => Nat.le_trans (p _ a) (by omega)

end Ctx
end Planar.SCPU
