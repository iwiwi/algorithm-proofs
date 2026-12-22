module
public import Planar.STransit

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit Credit QPiece
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Overlay}
    {j : ∀ i, (b i).a.F} {x y : ∀ i, (b i).a.V} {p : ∀ i, (b i).a.Selection}

theorem Stops.prepare (t : G.Stops b) (m : G.FaceOf b j) :
    G.Paid (fun i => ((b i).profile (j i)).cache) (fun i => (b i).z^12) :=
  (t.profile (j:=j) m).setup t.area.zone.unit (k:=8)
    (t.area.zone.marks.shrink (fun i => (b i).a.rim (j i))) t.area.few

theorem Stops.shifted (t : G.Stops b) (m : G.FaceOf b j)
    (c : G.Fast (fun i => ((b i).profile (j i)).cache))
    (n : G.Idx (fun i => (b i).d.b.a.v (y i))) (w : ∀ i, (b i).d.b.p.active (y i)) :
    G.Shifted (fun i => (b i).profile (j i)) (fun i => (b i).offset (y i)) := by
  refine ⟨⟨t.profile (j:=j) m,c⟩,fun i _ _ => (b i).fits _ _,?_⟩
  intro J H f e h q k
  exact @Stops.offset J H (fun l => b (f l)) e (fun l => y (f l))
    (t.pull h) k q (n.pull h) (fun _ => w _)

theorem Stops.charts (t : G.Stops b) (m : G.FaceOf b j)
    (c : G.Fast (fun i => ((b i).profile (j i)).cache)) :
    G.Paid (fun i => (b i).charts (j i)) (fun i => (b i).z^14) := by
  have d := t.area.marks
  have h := d.access
  have z := t.pull h
  have v := @Stops.shifted _ _ (fun l : Item (A:=fun i => (b i).a.V)
      (fun i => (b i).d.b.a.marks) => b l.i) (fun l => j l.i) (fun l => l.x)
    z (Idx.pull m h) (c.pull h) d.code (fun l => ((b l.i).d.b.a.active _).mp l.mem)
  have s := v.chart z.area.zone.unit z.area.few
  exact t.area.zone.unit.times (u:=6) t.area.targets d
    (fun i y => ((b i).profile (j i)).chart ((b i).offset y)) s

theorem Stops.block (t : G.Stops b) (m : G.FaceOf b j) :
    G.Paid (fun i => pair ((b i).profile (j i)).cache ((b i).charts (j i)))
      (fun i => (b i).z^14) := by
  apply (t.area.zone.unit.pad (t.prepare (j:=j) m) (by decide : 12 ≤ 14)).bind
  let K := G.extend (fun i => ((b i).profile (j i)).cache)
  have h : Access G K id := (Access.refl _).ext
  have c : K.Fast (fun i => ((b i).profile (j i)).cache) := K.here.right
  exact (c.paid _).pair ((t.pull h).charts (j:=j) (Idx.pull m h) c)

theorem Stops.blocks (t : G.Stops b) :
    G.Paid (fun i => (b i).blocks) (fun i => (b i).z^14) := by
  have k := t.area.zone.faces
  have h := @Stops.block _ (G.each (A:=fun i => (b i).a.F) (fun i => (b i).a.faces))
    (fun l => b l.i) (fun l => l.x) (t.pull k.access) k.idx
  exact k.write (t:=fun i => (b i).z^14) (fun i j => pair ((b i).profile j).cache
    ((b i).charts j)) h

theorem Transit.data (t : G.Transit b) :
    G.Paid (fun i => (b i).data) (fun i => (b i).z^14) := by
  apply (t.zone.unit.pad t.build (by decide : 11 ≤ 14)).bind
  let K := G.extend (fun i => (b i).sites)
  have h : Access G K id := (Access.refl _).ext
  have v : K.Stops b := ⟨t.pull h,K.here.right⟩
  exact (v.data.paid _).pair v.blocks

structure Combined (G : Ctx I) (b : I → Overlay) (p : ∀ i, (b i).a.Selection) : Prop where
  area : G.Transit b
  old : G.Fast (fun i => (b i).a.store (p i))
  data : G.Fast (fun i => (b i).data)

theorem Combined.pull (t : G.Combined b p) (h : Access G H f) :
    H.Combined (fun l => b (f l)) (fun l => p (f l)) :=
  ⟨t.area.pull h,t.old.pull h,t.data.pull h⟩

theorem Combined.stops (t : G.Combined b p) : G.Stops b := ⟨t.area,t.data.left⟩

theorem Combined.block (t : G.Combined b p) (m : G.FaceOf b j) :
    G.Fast (fun i => pair ((b i).profile (j i)).cache ((b i).charts (j i))) :=
  (t.data.right.get m).same (fun i => (b i).a.faces.read _ (j i))

theorem Combined.read (t : G.Combined b p) (m : G.Idx (fun i => (b i).d.b.a.v (x i)))
    (h : ∀ i, (b i).d.b.p.active (x i)) (n : G.Idx (fun i => (b i).d.b.a.v (y i)))
    (w : ∀ i, (b i).d.b.p.active (y i)) :
    G.Idx (fun i => (b i).cost (x i) (y i)) := by
  have a : G.Archive (fun i => (b i).a) p := ⟨t.area.zone,t.old⟩
  have u := @Archive.read I G (fun i => (b i).a) p x y a m h n (fun i => (b i).d.port (w i))
  let j i : (b i).a.F := ⟨_,((b i).d.b.a.place (x i) (h i)).1⟩
  have g := t.area.zone.survey.locate (x:=x) (Access.refl _) h m
  have d := t.block (j:=j) g.1
  have v := t.stops.shifted (j:=j) (y:=y) g.1 d.left n w
  have l i : (b i).d.b.a.pos (x i) < (b i).n (j i) :=
    ((b i).d.b.a.place _ (h i)).2.1
  have r := v.value g.2 l ((d.right.get n).same (fun i => sparse.entry (b i).d.b.a.inj
    (((b i).d.b.a.active _).mpr (w i)) _))
  refine (u.min r).same ?_
  intro i
  have q : ((b i).line (j i)).point ((b i).d.b.a.pos (x i)) = x i :=
    ((b i).d.b.a.place _ (h i)).2.2
  have c := (b i).exact_at (j i) (y i) _ (l i)
  rw [q] at c
  exact c

theorem Combined.lookup (t : G.Combined b p) : G.Lookup (fun i => (b i).now.b) :=
  fun ⦃_ _ _ x y⦄ h m n u v => (t.pull h).read (x:=x) (y:=y) u m v n

end Planar.SCPU.Ctx
