module
public import Planar.SNewLabels

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit
open scoped Classical

variable {I : Type} {G : Ctx I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop} {t k : I → Nat}

theorem Recovered.farm (b : G.Recovered a u p t)
    (y : G.Labeled a u (fun i => (a i).fillAt (u i) (p i)))
    (v : G.Idx k) (l : ∀ i, k i < (a i).len (u i)) :
    G.Paid (fun i => (a i).d.farm ((a i).fillAt (u i) (p i)) ((a i).sourceAt (u i) (k i)))
      (fun i => (a i).pace (u i) (p i) (t i)) :=
  ((y.columns.issue b.fill.old.depot v l).add (p:=p) (q:=fun i => (a i).newRows (u i) (p i))
    b.fill.old.kept (fun _ _ => Iff.rfl) b.used.rep.right.right (b.step v l).left).le
      (fun i => (a i).added (u i) (p i) (t i))

theorem Recovered.farms (b : G.Recovered a u p t)
    (y : G.Labeled a u (fun i => (a i).fillAt (u i) (p i))) :
    G.Paid (fun i => (a i).farms (u i) ((a i).fillAt (u i) (p i)))
      (fun i => (a i).bill (u i) (p i) (t i)) := by
  have h := atPlace_access G (fun i => (a i).len (u i))
  have m := b.fill.old.len
  let r i k := (a i).d.farm ((a i).fillAt (u i) (p i)) ((a i).sourceAt (u i) k)
  exact (atPlace_work (f:=r) m (fun i _ => (a i).pace (u i) (p i) (t i))
    ((b.pull h).farm (y.pull h) (atPlace_idx m.2) (fun j => j.below))).le
      (fun i => (a i).repeat_le ..)

abbrev Repaired (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U) (p : ∀ i, (a i).R → Prop)
    (t : I → Nat) := G.Paid (fun i => (a i).locked (u i) ((a i).fillAt (u i) (p i)))
      (fun i => (a i).bill (u i) (p i) (t i))

theorem Recovered.write (b : G.Recovered a u p t) : G.Repaired a u p t := by
  apply b.labels.bind
  let K := G.extend (fun i => (a i).labels (u i) ((a i).fillAt (u i) (p i)))
  have h : Access G K id := (Access.refl _).ext
  have d := b.pull h
  exact (d.fill.guard.data.paid _).pair ((K.here.right.paid _).pair
    (d.farms ⟨d.fill.guard,K.here.right⟩))

theorem Loaded.write (b : G.Loaded a u p t) : G.Repaired a u p t := by
  apply b.steps.bind
  let K := G.extend (fun i => (a i).steps (u i) (p i))
  have h : Access G K id := (Access.refl _).ext
  exact Recovered.write ⟨b.pull h,K.here.right⟩

theorem Refill.write (b : G.Refill a u p t) : G.Repaired a u p t := by
  apply b.plan.bind
  let K := G.extend (fun i => (a i).plan (u i) (p i))
  have h : Access G K id := (Access.refl _).ext
  exact Loaded.write ⟨b.pull h,K.here.right⟩

theorem Sprout.write (b : G.Sprout a u p t) : G.Repaired a u p t := by
  apply (b.prep.le (fun i => (a i).setup_le (u i) (p i) (t i))).bind
  let K := G.extend (fun i => (a i).prep (u i) (p i))
  have h : Access G K id := (Access.refl _).ext
  exact Refill.write ⟨b.pull h,K.here.right⟩

theorem Station.start (b : G.Station a u) (g : G.Depot (fun i => (a i).d)) :
    G.Sprout a u (fun _ _ => False) (fun i => (a i).d.area) := by
  have m : G.Columns a u (fun _ _ => False) :=
    ⟨b,(fun ⦃_ _ _ _⦄ _ _ => Check.const _ False),fun ⦃_ H _ _⦄ _ _ y =>
      H.null.same (fun i => False.elim (y i))⟩
  exact ⟨m,fun _ _ h => False.elim h,g,fun ⦃_ _ _ _⦄ h v l =>
    ((m.pull h).issue (g.pull h) v l).farm⟩

end Planar.SCPU.Ctx
