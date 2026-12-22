module
public import Planar.SIssued

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece
open scoped Classical

namespace Deck
variable (d : Deck) (s : d.V) (p q r : d.Row → Prop) (j : d.C.I)
theorem restate (h : ∀ x, q x → p x) :
    d.plot q s j = (d.child j).grove (d.rent p s j) (d.claim q j) :=
  d.plot_eq _ _ _ _ fun v t => by
    obtain ⟨m,u⟩ := t
    exact ite_eq_left (show d.claim p j v from ⟨m,h _ u⟩)

theorem batch_eq (z : Bool) (h : ∀ x, r x ↔ if q x then z = true else p x) (w : d.C.V j → Nat) :
    (d.child j).grove w (setSites (d.claim p j) z (d.chosenAt q j)) =
    (d.child j).grove w (d.claim r j) := by
  apply Pane.grove_same
  intro x m
  let a : {v // (d.C.child j).active v} := ⟨x,m⟩
  have y := d.claim_iff p j a
  have l := d.claim_iff r j a
  have k := (d.contains q j x).trans (d.claim_iff q j a)
  dsimp only [a] at y k l
  unfold setSites
  by_cases t : q ⟨j,x,m⟩
  · rw [ite_eq_left (k.mpr t),l,h,ite_eq_left t]
  · rw [ite_eq_right (fun e => t (k.mp e)),y,l,h,ite_eq_right t]
end Deck

namespace Ctx
variable {I : Type} {G : Ctx I} {d : I → Deck} {s : ∀ i, (d i).V}
    {p q r f : ∀ i, (d i).Row → Prop} {j : ∀ i, (d i).C.I} {z : I → Bool}

theorem Issued.patchAt (a : G.Issued d f s) (t : G.Tag d j)
    (g : G.Test z) (h : ∀ i x, r i x ↔ if q i x then z i = true else p i x)
    (l : ∀ i x, p i x → f i x) (u : ∀ i x, r i x → f i x)
    (m : G.Fast (fun i => (d i).batch (q i))) (b : G.Fast (fun i => (d i).farm (p i) (s i))) :
    G.Paid (fun i => (d i).plot (r i) (s i) (j i))
      (fun i => ((d i).chosenAt (q i) (j i)).length) := by
  have w := a.garden t
  have y := a.family.chosenAt (p:=q) m t
  have o := (a.depot.plot (s:=s) (p:=p) t b).same
    (fun i => (d i).restate (s i) (f i) (p i) (j i) (l i))
  have e := @Garden.set I G (fun i => (d i).child (j i))
    (fun i => (d i).rent (f i) (s i) (j i)) (fun i => (d i).claim (p i) (j i))
    z (fun i => (d i).chosenAt (q i) (j i)) w g y o
  apply e.same
  intro i
  exact ((d i).batch_eq (p i) (q i) (r i) (j i) (z i) (h i) ((d i).rent (f i) (s i) (j i))).trans
    ((d i).restate (s i) (f i) (r i) (j i) (u i)).symm

theorem Issued.patch (a : G.Issued d f s) (g : G.Test z)
    (h : ∀ i x, r i x ↔ if q i x then z i = true else p i x)
    (l : ∀ i x, p i x → f i x) (u : ∀ i x, r i x → f i x)
    (m : G.Fast (fun i => (d i).batch (q i))) (b : G.Fast (fun i => (d i).farm (p i) (s i))) :
    G.Paid (fun i => (d i).farm (r i) (s i)) (fun i => (d i).patchSize (q i)) := by
  let v := a.family.all
  let T := Item (A:=fun i => (d i).C.I) (fun i => (d i).children)
  have k := (a.pull v.access).patchAt (p:=fun i : T => p i.i) (q:=fun i : T => q i.i)
    (r:=fun i : T => r i.i) (j:=fun i : T => i.x) v.code (g.pull v.access)
    (fun i => h i.i) (fun i => l i.i) (fun i => u i.i) (m.pull v.access) (b.pull v.access)
  exact (v.build (fun i => (d i).plot (r i) (s i)) (fun i j => ((d i).chosenAt (q i) j).length)
    k).le (fun i => Nat.le_of_eq ((d i).size_of _))

theorem Issued.add (a : G.Issued d r s)
    (u : ∀ i x, p i x → r i x) (h : ∀ i x, q i x ↔ r i x ∧ ¬p i x)
    (m : G.Fast (fun i => (d i).batch (q i))) (b : G.Fast (fun i => (d i).farm (p i) (s i))) :
    G.Paid (fun i => (d i).farm (r i) (s i)) (fun i => (d i).patchSize (q i)) := by
  refine a.patch (p:=p) (q:=q) (r:=r) (Test.const G true) ?_ u (fun _ _ => id) m b
  intro i x;rw [h];have := u i x;split <;> grind

theorem Issued.remove (a : G.Issued d p s)
    (u : ∀ i x, r i x → p i x) (h : ∀ i x, q i x ↔ p i x ∧ ¬r i x)
    (m : G.Fast (fun i => (d i).batch (q i))) (b : G.Fast (fun i => (d i).farm (p i) (s i))) :
    G.Paid (fun i => (d i).farm (r i) (s i)) (fun i => (d i).patchSize (q i)) := by
  refine a.patch (p:=p) (q:=q) (r:=r) (Test.const G false) ?_ (fun _ _ => id) u m b
  intro i x;rw [h];have := u i x;split <;> grind

end Ctx
end Planar.SCPU
