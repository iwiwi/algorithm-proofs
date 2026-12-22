module
public import Planar.SBoard

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell

def stage : Phase → Nat
  | .size => 0
  | .marks => 1
  | .holes => 2

def selectPhase (k : Phase) (u v w : Nat) :=
  match k with
  | .size => u
  | .marks => v
  | .holes => w

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Board}
  {P : ∀ i, (b i).p.region.Tile → Prop} {k : I → Phase} {u v w : I → Nat}

def PhaseAt (G : Ctx I) (k : I → Phase) := G.Idx (fun i => stage (k i))

theorem PhaseAt.pull (h : G.PhaseAt k) (a : Access G H f) : H.PhaseAt (fun i => k (f i)) :=
  by unfold PhaseAt at *;exact h.pull a

theorem PhaseAt.const (G : Ctx I) (a : Phase) : G.PhaseAt (fun _ => a) :=
  Idx.const _ _

theorem PhaseAt.select (h : G.PhaseAt k) (x : G.Idx u) (y : G.Idx v) (z : G.Idx w) :
    G.Idx (fun i => selectPhase (k i) (u i) (v i) (w i)) := by
  unfold PhaseAt at h
  refine (Idx.choose (h.eq (Idx.const _ 0)) x (Idx.choose (h.eq (Idx.const _ 1)) y z)).same ?_
  intro i;cases k i <;> simp [stage,selectPhase]

theorem PhaseAt.advance (h : G.PhaseAt k) : G.PhaseAt (fun i => QPiece.next (k i)) :=
  (h.select (Idx.const _ 1) (Idx.const _ 2) (Idx.const _ 0)).same (by intro i;dsimp only;cases k i <;> rfl)

theorem Idx.sepCost (h : G.Idx u) : G.Idx (fun i => Region.sepCost (u i)) :=
  ((Idx.const _ 40).mul (((h.log2.add (Idx.const _ 2)).div (Idx.const _ 2)).twoPow
    ((h.2.log.add (Small.const _ 2)).le (fun _ => Nat.div_le_self ..)))).add (Idx.const _ 2)

theorem Ribbon.h (a : G.Ribbon b) : G.Idx (fun i => (b i).p.h) :=
  a.net.d.card (fun i => (b i).p.G.darts)
theorem Ribbon.n (a : G.Ribbon b) : G.Idx (fun i => (b i).p.n) :=
  a.net.v.card (fun i => (b i).p.G.vertices)
theorem Ribbon.faces (a : G.Ribbon b) : G.Idx (fun i => (b i).p.f) :=
  a.net.f.card (fun i => (b i).p.G.faces)
theorem Ribbon.marks (a : G.Ribbon b) : G.Idx (fun i => (b i).p.marks) :=
  a.port.count a.net.d (fun i => (b i).p.G.darts)
theorem Ribbon.holes (a : G.Ribbon b) : G.Idx (fun i => (b i).p.holes) :=
  a.hole.count a.net.f (fun i => (b i).p.G.faces)
theorem Ribbon.few_h (a : G.Ribbon b) : G.Small (fun i => (b i).p.h) :=
  a.net.d.few.le (fun i => Nat.le_of_eq ((b i).d.card (b i).p.G.darts).symm)

theorem Ribbon.owns (a : G.Ribbon b) (t : G.Inspect (fun i => (b i).tiles) P) :
    G.Inspect (fun i => (b i).d) (fun i => (b i).p.region.owns (P i)) :=
  fun ⦃_ _ _ _⦄ h m => t h ((a.pull h).base m)

theorem Ribbon.keep (a : G.Ribbon b) (t : G.Inspect (fun i => (b i).tiles) P) :
    G.Inspect (fun i => (b i).d) (fun i => (b i).p.region.keep (P i)) :=
  fun ⦃_ _ _ _⦄ h m => (a.owns t h m).or (a.owns t h ((a.net.pull h).rev m))

theorem Ribbon.old (a : G.Ribbon b) (t : G.Inspect (fun i => (b i).tiles) P) :
    G.Inspect (fun i => (b i).d) (fun i => (b i).p.region.oldPorts (P i)) :=
  fun ⦃_ _ _ _⦄ h m => (a.port h m).and (a.owns t h m)

theorem Ribbon.retained (a : G.Ribbon b) (t : G.Inspect (fun i => (b i).tiles) P) :
    G.Inspect (fun i => (b i).f) (fun i => (b i).p.region.retained (P i)) :=
  fun ⦃_ _ _ _⦄ h m => (a.hole h m).and (a.owns t h ((a.pull h).delegate m))

theorem Ribbon.tally (a : G.Ribbon b) (ph : G.PhaseAt k) :
    G.Idx (fun i => (b i).p.load (k i)) :=
  (ph.select a.h a.marks a.holes).same (by intro i;cases k i <;> rfl)

theorem Ribbon.share (a : G.Ribbon b) (t : G.Inspect (fun i => (b i).tiles) P)
    (ph : G.PhaseAt k) :
    G.Idx (fun i => (b i).p.region.share (b i).p.G (P i) (k i)) :=
  (ph.select ((a.owns t).count a.net.d (fun i => (b i).p.G.darts))
    ((a.old t).count a.net.d (fun i => (b i).p.G.darts))
    ((a.retained t).count a.net.f (fun i => (b i).p.G.faces))).same
    (by intro i;cases k i <;> rfl)

theorem Ribbon.accept (a : G.Ribbon b) (t : G.Inspect (fun i => (b i).tiles) P)
    (ph : G.PhaseAt k) :
    G.Check (fun i => (b i).p.region.Accept (b i).p.G (k i) (P i)) := by
  have y := a.fan.dual.bond t
  have c := (a.fan.cross t).count a.rays (fun i => (b i).p.region.rays (b i).p.G)
  have lim := ((Idx.const G 11).mul (a.tally ph)).add (Idx.const G 12)
  exact y.and ((Check.le c a.h.sepCost).and
    ((Check.le ((Idx.const _ 12).mul (a.share t ph)) lim).and
      (Check.le ((Idx.const _ 12).mul (a.share t.neg ph)) lim)))

end Ctx
end Planar.SCPU
