module
public import Planar.SRebuild

@[expose] public section

namespace Planar.SCPU
open Cell QPiece
variable {W k : Nat} {s : Site}

noncomputable def Ladder.base (a : Ladder W s (k+1)) (w : s.Weight) :=
  pair (s.raw w) (a.branch.childrenAt a.kids w)

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
   {s : I → Site} {a : ∀ i, Ladder W (s i) (k+1)}
   {w : ∀ i, (s i).Weight} {z v : I → Nat} {e : ∀ i, (s i).p.D}

structure Base (G : Ctx I) {s : I → Site} {W k} (a : ∀ i, Ladder W (s i) (k+1))
    (z : I → Nat) (w : ∀ i, (s i).Weight) : Prop where
  rooted : G.Rooted a z
  unit : G.UnitSize z
  legal : ∀ i, (s i).legal (w i)
  state : G.Fast (fun i => (a i).base (w i))

theorem Base.pull (p : G.Base a z w) (q : Access G H f) :
    H.Base (s:=fun j => s (f j)) (fun j => a (f j)) (fun j => z (f j)) (fun j => w (f j)) :=
  ⟨p.rooted.pull q,p.unit.pull q,fun _ => p.legal _,p.state.pull q⟩

theorem Base.assembly (p : G.Base a z w) :
    G.Assembly W (fun i => (a i).branch) w (fun i => z i^(k+2)) :=
  p.rooted.link p.unit p.legal p.state.right

theorem Base.tariffs (p : G.Base a z w) : G.Tariffs (s:=s) w :=
  p.rooted.scene.tariffs p.legal p.state.left

theorem Base.raw (p : G.Base a z w) (m : G.Idx (fun i => (s i).dart (e i))) (n : G.Idx v) :
    G.Fast (fun i => (s i).raw ((s i).change (w i) (e i) (v i))) :=
  rawChange (s:=s) (x:=e) (w:=w) p.state.left m n

theorem Base.update (p : G.Base a z w) (m : G.Idx (fun i => (s i).dart (e i)))
    (n : G.Idx v) (h : ∀ i, v i ≤ (s i).fee) :
    G.Paid (fun i => (a i).base ((s i).change (w i) (e i) (v i))) (fun i => z i^(2*k+1)) := by
  let q := fun i => (a i).branch
  let j := fun i => (q i).owner (e i)
  have a₁ := p.rooted.branch.links
  have a₂ := p.rooted.scene
  have u := p.raw (e:=e) m n
  have r : G.Contents (s:=s) q (fun i => (a i).kids) w := p.state.right
  have i := a₁.owner (e:=e) (Access.refl G) m
  have b := p.rooted.child (j:=j) (Access.refl G) i
  have d := a₂.tariffs (w:=fun i => (s i).change (w i) (e i) (v i))
    (fun i => (s i).safe (p.legal i) _ (h i)) u
  have c := a₁.sub (j:=j) a₂ d i
  have y := b.build (w:=fun i : I => (q i).price ((s i).change (w i) (e i) (v i)) (j i))
    p.unit c
  apply (u.paid _).pair
  apply r.update (e:=e) W i v
  exact y.same (fun i => congrArg ((a i).kids (j i)) ((q i).edit W _ _ _))

theorem Rooted.initialize (u : G.Rooted a z) (d : G.UnitSize z) (p : G.Tariffs (s:=s) w)
    (r : G.Bound (fun i => (s i).p.h) (fun i => z i^(2*(k+1)+1))) :
    G.Paid (fun i => (a i).base (w i)) (fun i => z i^(2*(k+1)+1)) := by
  have y := (u.build d p).right
  have h := y.same (Y:=fun i => (a i).branch.childrenAt (a i).kids (w i))
    (fun i => by rw [(a i).step];rfl)
  exact ((p.pack u.scene).weaken r).pair h

end Ctx
end Planar.SCPU
