module
public import Planar.SFaceCost

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QCircuit.Layout Credit QPiece
open scoped Classical
variable {I J : Type} {G : Ctx I} {a : I → Shore} {r : I → Rise} {u : ∀ i, (a i).U}
  {P : ∀ i, (a i).Selection} {k : I → Nat} {x : ∀ i, (a i).R} {y : ∀ i, (a i).V}

theorem Coast.beginGroup (b : G.Coast a) (d : G.Depot (fun i => (a i).d)) (v : G.Source a u) :
    G.Paid (fun i => (a i).locked (u i) ((a i).start (u i))) (fun i => (a i).z^15) := by
  have g : G.Station a u := ⟨b,v⟩
  exact (g.start d).write.weaken
    (((Bound.self G (fun i => (a i).z^11)).more (b.unit.le _ 15 (by decide))).add
      (b.unit.mul b.hplus (b.unit.plusOne (b.atlas.bound.mul_const 3))) |>.shrink
        (fun i => (a i).start_time (u i)))

theorem Coast.start (b : G.Coast a) (d : G.Depot (fun i => (a i).d)) :
    G.Paid (fun i => (a i).state (a i).start) (fun i => (a i).z^17) := by
  have h : Access G (G.each (fun i => Dict.fin (a i).g)) Item.i := item_access ..
  exact b.unit.batch (u:=15) b.g b.groups (fun i u => (a i).locked u ((a i).start u))
    ((b.pull h).beginGroup (u:=Item.x) (d.pull h) b.g.hereFin)

theorem Rising.update (b : G.Rising r) :
    G.Paid (fun i => (r i).fresh.state (r i).next) (fun i => (r i).amount) := by
  have h : Access G (G.each (fun i => Dict.fin (r i).a.g)) Item.i := item_access ..
  have g := b.data.area.g
  exact g.sequence (f:=fun i u => (r i).fresh.locked u ((r i).next u)) (w:=fun i => (r i).work)
    ((b.pull h).group (g:=Item.x) g.hereFin)

theorem Filed.read (b : G.Filed a P) (v : G.Idx k) (z : ∀ i, k i < (a i).m)
    (m : G.Slot a x) :
    G.Idx (fun i => (a i).price ((a i).line.point (k i)) ((a i).addr (x i))) := by
  let w i := Blocks.cover (a i).positive (z i)
  let s i := (w i).choose
  have t : G.Source a s := (v.div b.area.h).same (fun i => (w i).choose_spec.1.symm)
  have j := v.sub (b.area.lo t)
  have q i : (a i).B.has (s i) (k i) := (w i).choose_spec.2
  have y := (b.locked t).labels.read m j (fun i => by
    have := q i;unfold Blocks.has at this;unfold Shore.len;omega)
  exact y.same (fun i => by
    unfold Shore.sourceAt
    rw [Nat.add_sub_of_le (q i).1])

theorem Filed.look (b : G.Filed a P) (v : G.Idx k) (z : ∀ i, k i < (a i).m)
    (m : G.Port a y) (q : ∀ i, (a i).d.plain (y i)) :
    G.Idx (fun i => (a i).price ((a i).line.point (k i)) (y i)) := by
  have w := b.area.atlas.family.place (y:=y) q m
  have r := b.read (x:=fun i : I => (a i).d.place (y i) (q i)) v z w
  exact r.same fun i => congrArg _ ((a i).d.place_eq _ _)

end Planar.SCPU.Ctx
