module
public import Planar.SEvery

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QCircuit.Layout Credit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
   {u : ∀ i, (a i).U} {v : ∀ i, (a i).V} {x : ∀ i, (a i).R} {k : I → Nat}

structure Coast (G : Ctx I) (a : I → Shore) : Prop where
  atlas : G.OpenMap (fun i => (a i).d) (fun i => (a i).z^9)
  survey : G.Survey (p:=fun i => (a i).d.b.p) (fun i => (a i).d.b.a)
  search : G.Meets (fun i => (a i).d.b) (fun i => (a i).z^9)
  data : G.Fast (fun i => (a i).d.bundle)
  z : G.Idx (fun i => (a i).z)
  face : G.Idx (fun i => (a i).d.b.a.f (a i).j)
  groups : G.Bound (fun i => (a i).g) (fun i => (a i).z^2)

abbrev Source (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) := G.Idx (fun i => (u i).val)
abbrev Port (G : Ctx I) (a : I → Shore) (v : ∀ i, (a i).V) := G.Named (fun i => (a i).d) v
abbrev Slot (G : Ctx I) (a : I → Shore) (x : ∀ i, (a i).R) := G.RowID (fun i => (a i).d) x
abbrev NamesOn (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) :=
  G.Names (fun i => (a i).d) (fun i => (a i).points (u i))
abbrev Checks (G : Ctx I) (a : I → Shore) (p : ∀ i, (a i).R → Prop) :=
  G.Inspect (A:=fun i => (a i).R) (fun i => (a i).d.rows) p

theorem Coast.pull (b : G.Coast a) (h : Access G H f) : H.Coast (fun j => a (f j)) :=
  ⟨b.atlas.pull h,b.survey.pull h,b.search.pull h,b.data.pull h,b.z.pull h,
    b.face.pull h,b.groups.pull h⟩

theorem Coast.unit (b : G.Coast a) : G.UnitSize (fun i => (a i).z) :=
  ⟨fun i => (a i).pos,b.z.2⟩

theorem Coast.rows (b : G.Coast a) : G.Inventory (fun i => (a i).d) :=
  ⟨b.atlas.family,b.data⟩

theorem Coast.count (b : G.Coast a) :
    G.Bound (fun i => (a i).d.rows.size) (fun i => (a i).z^9) :=
  b.atlas.bound.shrink (fun i => by rw [Deck.dimension];exact Nat.le_add_left ..)

theorem Coast.sites (b : G.Coast a) (u : ∀ i, (a i).U) :
    G.Bound (fun i => ((a i).sites (u i)).length) (fun i => (a i).z^2) :=
  b.unit.divide (u:=7) b.count (fun i => Nat.le_trans ((a i).site_count _)
    (Nat.le_of_eq (a i).d.dimension.symm))

theorem Coast.point (b : G.Coast a) (y : G.Slot a x) :
    G.Port a (fun i => (a i).addr (x i)) := b.rows.point y

theorem Coast.m (b : G.Coast a) : G.Idx (fun i => (a i).m) :=
  b.survey.rim (j:=fun i => (a i).j) (Access.refl G) (fun i => (a i).hole) b.face

theorem Coast.h (b : G.Coast a) : G.Idx (fun i => (a i).h) := b.z.pow 6
theorem Coast.quota (b : G.Coast a) : G.Idx (fun i => (a i).H) := b.z.pow 7

theorem Coast.g (b : G.Coast a) : G.Idx (fun i => (a i).g) :=
  ((b.m.add b.h).sub (Idx.const G 1)).div b.h

theorem Coast.lo (b : G.Coast a) (w : G.Source a u) :
    G.Idx (fun i => (a i).B.lo (u i)) := Idx.mul w b.h

theorem Coast.hi (b : G.Coast a) (w : G.Source a u) :
    G.Idx (fun i => (a i).B.hi (u i)) :=
  (((b.lo w).add b.h).sub (Idx.const _ 1)).min (b.m.sub (Idx.const _ 1))

theorem Coast.len (b : G.Coast a) (w : G.Source a u) :
    G.Idx (fun i => (a i).len (u i)) := (b.hi w).increment.sub (b.lo w)

theorem Coast.atPos (b : G.Coast a) (y : G.Idx k) (r : ∀ i, k i < (a i).m) :
    G.Port a (fun i => (a i).line.point (k i)) :=
  b.survey.point (j:=fun i => (a i).j) (Access.refl G) (fun i => (a i).hole) b.face y r

theorem Coast.left (b : G.Coast a) (w : G.Source a u) :
    G.Port a (fun i => (a i).left (u i)) :=
  b.atPos (b.lo w) (fun i => (a i).B.valid ((a i).B.at_lo _))

theorem Coast.right (b : G.Coast a) (w : G.Source a u) :
    G.Port a (fun i => (a i).right (u i)) :=
  b.atPos (b.hi w) (fun i => (a i).B.bound _)

theorem Coast.join (b : G.Coast a) (w : G.Source a u) (y : G.Port a v) :
    G.Paid (fun i => nat ((a i).d.b.a.v ((a i).join (u i) (v i)))) (fun i => (a i).z^9) :=
  (show G.Meets (fun i => (a i).d.b) (fun i => (a i).z^9) from b.search) (a:=fun i => (a i).left (u i)) (b:=fun i => (a i).right (u i)) (v:=v)
    (Access.refl _) (b.left w) (b.right w) y

theorem Coast.points (b : G.Coast a) (w : G.Source a u) :
    G.Paid (fun i => seq (fun x => nat ((a i).d.b.a.v x)) ((a i).points (u i)))
      (fun i => (a i).z^6) := by
  let n i := (a i).len (u i)
  let v i k := nat ((a i).d.b.a.v ((a i).line.point ((a i).B.lo (u i)+k)))
  have t := atPlace_access G n
  have r := (b.pull t).atPos (((b.lo w).pull t).add (atPlace_idx (b.len w).2))
    (fun j => (a j.i).B.valid ((a j.i).side _ _ j.below))
  exact (((b.len w).collect (v:=v) r.1).le (fun i => (a i).width _)).same
    (by intro i;rw [Shore.points,seq_map])

theorem Coast.length (_ : G.Coast a) (u : ∀ i, (a i).U) :
    G.Bound (fun i => ((a i).points (u i)).length) (fun i => (a i).z^6) :=
  Bound.le _ (fun i => by rw [Shore.length];exact Shore.width ..)

end Planar.SCPU.Ctx
