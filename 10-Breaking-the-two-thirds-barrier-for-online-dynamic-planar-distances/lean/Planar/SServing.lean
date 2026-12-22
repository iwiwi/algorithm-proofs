module
public import Planar.SVersion

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit Target
open scoped Classical
variable {D E W : Nat} {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {a : I → Problem D E} {u : ∀ i, Version W (a i)} {w : ∀ i, Weights (a i).m}
    {j : ∀ i, (a i).J} {r : ∀ i, Assignment W (a i)}

abbrev ChildID (G : Ctx I) {D E : Nat} (a : I → Problem D E) (j : ∀ i, (a i).J) :=
  G.Idx (fun i => (a i).branch.tag (j i))

theorem Planned.tile (b : G.Planned a W) (m : G.ChildID a j) :
    G.Equipped (fun i => (a i).tile W (j i)) := by
  refine ⟨b.child (j:=j) (Access.refl G) m,b.z,?_,
    ladderArea (s:=fun i => (a i).branch.sub W (j i)) (k:=8)
      (a:=fun i => ((a i).top W).next (j i)) b.size.height
      (fun i => (a i).proper W (j i))⟩
  apply Bound.product b.size.height.floor
  intro i
  exact Nat.le_trans ((a i).proper W (j i)).top.2 (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem Planned.tiles (b : G.Planned a W) :
    G.Bound (fun i => (a i).branch.children.length) (fun i => (a i).z^7) :=
  b.size.len.shrink (fun i => Nat.le_of_eq (a i).branch.length)

structure Serving (G : Ctx I) {D E W} {a : I → Problem D E} (u : ∀ i, Version W (a i)) : Prop where
  size : G.Sized a
  room : 50 ≤ W
  data : G.Fast (fun i => (u i).data)

theorem Serving.pull (b : G.Serving u) (h : Access G H f) :
    H.Serving (a:=fun i => a (f i)) (fun i => u (f i)) :=
  ⟨b.size.pull h,b.room,b.data.pull h⟩

theorem Serving.plan (b : G.Serving u) : G.Planned a W := ⟨b.size,b.room,b.data.left⟩

theorem Serving.child (b : G.Serving u) (m : G.ChildID a j) :
    G.Saved (t:=fun i => (a i).tile W (j i)) (fun i => (u i).child (j i)) :=
  ⟨b.plan.tile (j:=j) m,(b.data.right.get m).same (fun i => (u i).read _)⟩

theorem Serving.assembly (b : G.Serving u) :
    G.Assembly (s:=fun i => (a i).site) W (fun i => (a i).branch)
      (fun i => (a i).prices (u i).w) (fun i => (a i).z^15) := by
  refine ⟨b.plan.scene,b.plan.links,fun i => (a i).bounded (u i).legal,?_⟩
  intro J H f j h k
  have s := (b.pull h).child (j:=j) k
  have y := s.service.weaken (v:=fun l => (a (f l)).z^15)
    (Bound.le H (fun l => b.size.unit.le 9 15 (by decide) (f l)))
  have e : (fun l => ((u (f l)).child (j l)).w) = (fun l => (a (f l)).localPrice (u (f l)).w (j l)) :=
    funext fun _ => (u _).sync _
  rw [e] at y
  exact y

theorem Serving.ask (b : G.Serving u) {x y : ∀ i, Fin (a i).n}
    (v : G.Idx (fun i => (x i).val)) (m : G.Idx (fun i => (y i).val)) :
    G.Paid (fun i => nat (encode ((a i).response (u i).w (x i) (y i)))) (fun i => (a i).z^15) :=
  b.plan.reply (w:=fun i => (u i).w) (x:=x) (y:=y) b.assembly v m

theorem Planned.credit (b : G.Planned a W) (u : ∀ i, Version W (a i)) :
    G.Bound (fun i => (u i).credit) (fun i => (a i).z^24) := by
  have h := b.links.children
  have v := (b.pull h.access).tile (j:=fun k => k.x) h.code
  have r := v.credit (fun k => (u k.i).child k.x)
  have p := Bound.sum (A:=fun i => (a i).J)
    (L:=fun i => (a i).branch.children) (code:=fun i x => nat ((a i).branch.tag x))
    (x:=fun i j => ((u i).child j).credit) (y:=fun i _ => (a i).z^17) r
  refine p.trans ((b.size.unit.mul (b.size.unit.inc 17) b.tiles).shrink ?_)
  intro i;rw [total_const,Nat.succ_mul,Nat.add_comm];exact Nat.le_refl _

end Planar.SCPU.Ctx
