module
public import Planar.SNet

@[expose] public section

namespace Planar.SCPU.Net
open QCircuit QCircuit.Layout

variable {b : Net} {S : b.D → Prop} {x y : b.V} {j : Nat} {a : b.A.Tree}

structure Forest (b : Net) (S : b.D → Prop) : Prop where
  span : b.A.Spans S
  sym : b.A.Sym S

theorem everything (b : Net) : b.Forest (fun _ => True) := ⟨full b.ok,fun _ => Iff.rfl⟩

theorem cotree (b : Net) (a : b.A.Tree) : b.dual.Forest a.outside :=
  ⟨a.co_span b.ok b.d.index,a.sym_out⟩

variable (b S) (ok : b.Forest S) (r : b.V)

noncomputable def dist (v : b.V) := (bfs b.ok ok.span ok.sym r).choose.depth v

theorem dist_zero : b.dist S ok r r = 0 := by
  let w := bfs b.ok ok.span ok.sym r
  change w.choose.depth r = 0
  exact (congrArg w.choose.depth w.choose_spec.1.symm).trans w.choose.zero

theorem shallow (d : b.D) (h : S d) :
    b.dist S ok r (b.A.vertex d) ≤ b.dist S ok r (b.A.End d)+1 :=
  (bfs b.ok ok.span ok.sym r).choose_spec.2.2 d h

def Candidate (b : Net) (S : b.D → Prop) (ok : b.Forest S) (r x : b.V) (d : b.D) :=
  b.A.vertex d = x ∧ (x ≠ r → S d ∧ b.dist S ok r x = b.dist S ok r (b.A.End d)+1)

theorem possible (x) : ∃ d, b.Candidate S ok r x d := by
  let w := bfs b.ok ok.span ok.sym r
  refine ⟨w.choose.pick x,w.choose.origin x,fun ne => ?_⟩
  have t : x ≠ w.choose.root := fun eq => ne (eq.trans w.choose_spec.1)
  exact ⟨w.choose_spec.2.1 _ (.inl (w.choose.up_pick t)),w.choose.rise _ t⟩

noncomputable def parentDart (x) := b.d.menu.find (b.Candidate S ok r x) (b.possible S ok r x)

theorem parent_ok (x) : b.Candidate S ok r x (b.parentDart S ok r x) := Menu.ok ..

noncomputable def breadth : b.A.Tree where
  dual := b.ok.dual
  root := r
  pick := b.parentDart S ok r
  origin x := (b.parent_ok S ok r x).1
  depth := b.dist S ok r
  zero := b.dist_zero S ok r
  rise x h := ((b.parent_ok S ok r x).2 h).2

theorem fits : (b.breadth S ok r).Within S :=
  Tree.keeps _ ok.sym (fun x ne => ((b.parent_ok S ok r x).2 ne).1)

theorem dist_lt (x) : b.dist S ok r x < b.v.size :=
  (b.breadth S ok r).level_lt b.v.index x

theorem dist_wave (k) (x) : Wave (b.edge S) r k x ↔ b.dist S ok r x ≤ k := by
  induction k generalizing x with
  | zero =>
    have m := b.dist_zero S ok r
    constructor
    · intro e
      rw [show x = r from e,m];exact Nat.le_refl _
    · intro e
      apply Classical.byContradiction
      intro ne
      have pos : 0 < b.dist S ok r x := (b.breadth S ok r).positive ne
      omega
  | succ k ih =>
    constructor
    · rintro (u|⟨y,q,d,rfl,rfl,h⟩)
      · exact Nat.le_succ_of_le ((ih _).mp u)
      · have z := b.shallow S ok r (b.A.rev d) ((ok.sym d).mp h)
        rw [End,b.ok.dual] at z
        exact Nat.le_trans z (Nat.succ_le_succ ((ih _).mp q))
    · intro m
      by_cases z : x = r
      · subst x; exact Wave.start
      let d := b.parentDart S ok r x
      have e := (b.parent_ok S ok r x).2 z
      have eq : b.A.End (b.A.rev d) = x := by rw [End,b.ok.dual]; exact (b.parent_ok S ok r x).1
      exact .inr ⟨b.A.End d,(ih _).mpr (by unfold d;omega),_,rfl,eq,(ok.sym d).mp e.1⟩

theorem exact_level (k) (x) : b.dist S ok r x = k ↔
    Wave (b.edge S) r k x ∧ (k = 0 ∨ ¬Wave (b.edge S) r (k-1) x) := by
  rw [b.dist_wave S ok r,b.dist_wave S ok r]
  omega

variable {b}
def branchStep (b : Net) (a : b.A.Tree) (x y : b.V) := y ≠ a.root ∧ a.parent y = x

theorem branch_reach : Reach (b.branchStep a) x y ↔ a.Under x y := by
  refine ⟨fun k => k _ ?_ .self,?_⟩
  · rintro u v h ⟨n,rfl⟩
    exact .child _ n h
  · intro h
    induction h with
    | self => exact .start
    | child u n _ ih => exact ih.more ⟨n,rfl⟩

end Planar.SCPU.Net
