module
public import Planar.SChild

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell Credit

theorem Batch.vol {b : Board} (w : Batch b) (j) :
    (w.C.child j).h ≤ b.p.h := by
  let a := w.C.atChild j
  have z := le_subset (ys:=b.p.G.darts.list)
    (map_nodup (w.C.child j).G.darts.unique a.one) (by intro;intro;exact b.p.G.darts.all _)
  simpa only [List.length_map,Index.length] using z

theorem Batch.dim {b : Board} (w : Batch b) :
    w.C.dimension ≤ b.p.h * w.C.len := by
  have m (j) : Division.visits (w.C.child j) ≤ b.p.h :=
    Nat.le_trans (w.C.child j).visible (Nat.le_trans (w.C.child j).mark_bound (w.vol j))
  exact Nat.le_trans (total_bound w.C.idx.list (w:=fun j => Division.visits (w.C.child j))
    (fun j _ => m j)) (Nat.le_of_eq (congrArg (b.p.h * ·) w.C.idx.length))

namespace Ctx
variable {I : Type} {G : Ctx I} {A : I → Type}
   {d : ∀ i, Dict (A i)} {z n : I → Nat}
   {b : I → Board} {s : I → Drawing} {w : ∀ i, Batch (b i)}

theorem Enum.total (u : G.Enum d) (q : ∀ i, Index (A i) (n i)) (g : ∀ i, A i → Nat)
    (c : G.Count z) (l : ∀ i x, g i x ≤ z i) (t : (G.each d).Idx (fun j => g j.i j.x)) :
    G.Idx (fun i => Credit.total (g i) (q i).list) := by
  let v i L := nat (Credit.total (g i) L)
  let k i x := nat ((d i).key x)
  have r : G.Paid (fun i => v i (d i).xs) (fun i => (d i).size) := by
    apply foldLinear u.ro.list v (Idx.const G 0).1
    let H := G.withTail (fun i => (d i).xs) k v
    have h := tail_access G (fun i => (d i).xs) k v
    have m : H.Idx (fun j => Credit.total (g j.i) j.xs) :=
      ⟨H.here.right,((c.mul u.few.count).pull (u.access.comp h)).mono (fun j =>
        Nat.le_trans (total_bound j.xs (fun x _ => l _ x)) (Nat.mul_le_mul_left _ j.tail.length_le))⟩
    exact ((t.pull h).add m).1
  refine ⟨(r.quick u.few).same (fun i => congrArg nat (total_perm ((d i).perm (q i)) _)),
    (c.mul (u.card q).2).mono ?_⟩
  intro i
  exact Nat.le_trans (total_bound (q i).list (fun x _ => l _ x))
    (Nat.le_of_eq (congrArg (z i * ·) (q i).length))

theorem Collected.dim (u : G.Collected w) (a : G.Ribbon b) :
    G.Idx (fun i => (w i).C.dimension) := by
  have h := u.ids.access
  have r := (u.pull h).child (a.pull h) u.ids.idx
  exact u.ids.total (fun i => (w i).C.idx)
    (fun i x => Division.visits ((w i).C.child x)) a.h.2
    (fun i x => Nat.le_trans ((w i).C.child x).visible
      (Nat.le_trans ((w i).C.child x).mark_bound ((w i).vol x)))
    (r.active.count r.net.v (fun j => ((w j.i).C.child j.x).G.vertices))

theorem Drawn.navigation (t : G.Drawn s) {w : ∀ i, Batch (s i).b}
    (u : G.Collected (b:=fun i => (s i).b) w) :
    G.Fast (fun i => (s i).navigation (w i)) := by
  have v := t.ribbon.net.v
  refine u.ids.names.pair ((u.dim t.ribbon).1.pair
    ((u.who.tab t.ribbon.net.d).pair (v.tab _ ?_)))
  exact ((u.pull v.access).owner ((t.ribbon.pull v.access).corner v.idx)).1

theorem Capacities.navigation (c : G.Capacities s)
    {w : ∀ i, Batch (s i).b}
    (size : G.Count (fun i => (w i).C.len)) (tag : G.Codes (fun i => (w i).ids.key))
    (r : G.Fast (fun i => (s i).navigation (w i))) :
    G.Links (s:=fun i => (s i).site) (fun i => (s i).branch (w i)) := by
  refine ⟨⟨tag,r.left⟩,size,⟨r.right.left,(c.h.mul size).mono (fun i => (w i).dim)⟩,?_,?_⟩
  · intro J H f e t k
    have v : H.Idx (fun j => (s (f j)).b.d.key (e j)) :=
      k.same (fun j => congrFun (s (f j)).same (e j))
    have entry : G.Fast (fun i => (s i).b.d.record (fun e => nat ((w i).who e))) :=
      r.right.right.left
    exact ⟨(entry.pull t).digit v,(tag.pull t).count (fun j => (w (f j)).C.host (e j))⟩
  · intro J H f x t k
    have entry : G.Fast (fun i => (s i).b.v.record (fun x => nat ((w i).who ((s i).b.corner x)))) :=
      r.right.right.right
    exact ⟨(entry.pull t).digit (x:=x) k,(tag.pull t).count _⟩

end Ctx
end Planar.SCPU
