module
public import Planar.SAnnular

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QBox
open scoped Classical

variable {I : Type} {G : Ctx I} {n m h : I → Nat} {X Y : I → List Nat}
    {p : I → Plane} {b : ∀ i, QBox.Bands (p i)}

namespace Bands

def ctx (G : Ctx I) (X Y : I → List Nat) (h : I → Nat) :=
  (G.use (State.i (X:=X) (Y:=Y) (h:=h))).extend
    (fun v => pair (nat v.k) (pair (seq nat v.x) (seq nat v.y)))

theorem access (G : Ctx I) (X Y : I → List Nat) (h : I → Nat) :
    Access G (ctx G X Y h) State.i := extend_access ..

theorem level (G : Ctx I) (X Y : I → List Nat) (u : G.Small h) :
    (ctx G X Y h).Small State.k :=
  (u.pull (access ..)).le State.fuel

theorem idx (G : Ctx I) (X Y : I → List Nat) (u : G.Small h) :
    (ctx G X Y h).Idx State.k :=
  ⟨(ctx G X Y h).here.right.left,(level G X Y u).count⟩

theorem prepare (a : G.BandsAt b X Y) (u : G.Count n) (w : G.Count m)
    (s : ∀ i, inside (X i) (n i)) (t : ∀ i, inside (Y i) (m i)) (h : I → Nat) :
    (ctx G X Y h).Paid (fun v => bandOutput (b v.i) v.x v.y) charge := by
  have j := access G X Y h
  have z := a.pull j State.subx State.suby
  exact z.run (ctx G X Y h).here.right.right.left (ctx G X Y h).here.right.right.right
    (u.pull j) (w.pull j) (fun v x p => s _ _ (v.subx p)) (fun v x p => t _ _ (v.suby p))

theorem test (u : G.Small h)
    (y : (ctx G X Y h).Paid (fun v => bandOutput (b v.i) v.x v.y) charge) :
    (ctx G X Y h).Paid (fun v => bit (more b v)) charge := by
  let K := ctx G X Y h
  let L := K.extend (fun v => bandOutput (b v.i) v.x v.y)
  have k : L.Idx State.k := (idx G X Y u).ext _
  have x : L.Fast (fun v => seq nat (pending b v)) := L.here.right.left
  exact y.finish (((Idx.const _ 0).lt k).and (Fast.listEmpty (A:=fun _ => Nat)
    (code:=fun _ => nat) (L:=pending b) x).neg)

theorem children (w : G.Count m) (t : ∀ i, inside (Y i) (m i)) (u : G.Small h)
    (y : (ctx G X Y h).Paid (fun v => bandOutput (b v.i) v.x v.y) charge) :
    ((ctx G X Y h).on (fun v => more b v = true)).Paid
      (fun v => pair ((ctx G X Y h).env (l v)) ((ctx G X Y h).env (r v)))
      (fun v => charge v.val) := by
  let K := ctx G X Y h
  have j := access G X Y h
  have a := Keys.num (w.pull j) (X:=State.y) (fun v x z => t _ _ (v.suby z))
  have k := (idx G X Y u).sub (Idx.const _ 1)
  obtain ⟨lo,hi⟩ := a.halves k ((level G X Y u).le (fun _ => Nat.sub_le ..))
    K.here.right.right.right
  have z := K.here.left.paid charge
  have i := k.1.paid charge
  have L := z.pair (i.pair (y.left.pair (lo.le (fun _ => Nat.le_add_left ..))))
  have R := z.pair (i.pair (y.left.pair (hi.le (fun _ => Nat.le_add_left ..))))
  exact (L.pair R).use Subtype.val

noncomputable def ret (G : Ctx I) (b : ∀ i, QBox.Bands (p i)) (X Y : I → List Nat) (h : I → Nat) :=
  ((ctx G X Y h).use (Subtype.val : Live b X Y h → _)).extend
    (fun v => pair (seq box (boxes b (l v))) (seq box (boxes b (r v))))

theorem merge (t : ∀ i, Data (b i) (X i) (Y i)) (u : G.Small h)
    (y : (ctx G X Y h).Paid (fun v => bandOutput (b v.i) v.x v.y) charge) :
    (ret G b X Y h).Paid (fun v => seq box (boxes b v.val)) (fun v => charge v.val) := by
  let H := ret G b X Y h
  have f : Access (ctx G X Y h) H Subtype.val := extend_access ..
  have z : H.Paid (fun v => seq box (levels (b v.val.i) v.val.x v.val.y))
      (fun v => charge v.val) := (y.pull f).right
  have a := append (G:=H) (A:=fun _ => QBox.Box) (L:=fun v => boxes b (l v))
    (R:=fun v => boxes b (r v)) (code:=fun _ => box) H.here.right.left H.here.right.right
  have k := (level G X Y u).pull f
  have v := a.product (t:=fun v => charge v.val)
    ((Small.const H 3).add ((Small.const H 6).mul k)) (leftLength t)
  apply (z.pair v).bind
  let K := H.extend (fun v => pair (seq box (levels (b v.val.i) v.val.x v.val.y))
    (seq box (boxes b (l v) ++ boxes b (r v))))
  have r := append (G:=K) (A:=fun _ => QBox.Box) (L:=fun v => levels (b v.val.i) v.val.x v.val.y)
    (R:=fun v => boxes b (l v) ++ boxes b (r v)) (code:=fun _ => box)
    K.here.right.left K.here.right.right
  exact (r.quick (Small.const K 3)).paid _ |>.same (fun j => congrArg _ (join j))

theorem run (a : G.BandsAt b X Y) (u : G.Count n) (w : G.Count m)
    (s : ∀ i, inside (X i) (n i)) (t : ∀ i, inside (Y i) (m i)) (k : G.Small h) :
    (ctx G X Y h).Paid (fun v => seq box (boxes b v)) (cost b) := by
  have y := prepare a u w s t h
  refine fork (P:=more b) (test k y) l r (children w t k y) ?_
    (merge a.data k y) (fun _ => ⟨rfl,rfl⟩) (pay a.data) (fun _ => Nat.le_add_right ..)
  exact (y.right.use Subtype.val).same (fun v => congrArg (seq box) (leaf v.val v.property))

end Bands

theorem BandsAt.boxes (a : G.BandsAt b X Y) (u : G.Count n) (w : G.Idx m)
    (s : ∀ i, inside (X i) (n i)) (t : ∀ i, inside (Y i) (m i))
    (x : G.Fast (fun i => seq nat (X i))) (y : G.Fast (fun i => seq nat (Y i))) :
    G.Paid (fun i => seq box (QBox.rectangles (b i) (QBox.depth (m i)) (X i) (Y i)))
      (fun i => (X i).length+(Y i).length) := by
  let h := fun i => QBox.depth (m i)
  have c : G.Small h := w.2.log.add (Small.const _ 1)
  let j (i : I) : Bands.State X Y h :=
    ⟨i,X i,Y i,h i,List.Subset.refl _,List.Subset.refl _,Nat.le_refl _,(t i).block⟩
  have e : Access (Bands.ctx G X Y h) G j :=
    ⟨fun _ => rfl,(w.log2.increment.1.pair (x.pair y)).add⟩
  exact ((Bands.run a u w.2 s t c).pull e).product
    ((Small.const _ 1).add (((Small.const _ 2).mul c).mul (Small.const _ 2)))
    (fun i => Bands.cap (j i) b)

end Planar.SCPU.Ctx
