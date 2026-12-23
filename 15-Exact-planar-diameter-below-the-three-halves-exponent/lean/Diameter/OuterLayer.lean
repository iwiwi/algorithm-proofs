module

public import Diameter.LeafLayer

@[expose] public section

/-!
# One layer of exterior calls

Pairs still present together in some child can be deferred. Every
other required pair is accounted for by a disk call on a child
containing its source.
-/

namespace Diameter.Carve

open Planar.QCircuit Opening

variable {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {n h f k z t R N H L D r d P C A : Nat} {o : Origin G}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {g : Layer G}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (a : Sizes) (clear : Clear a n h f k)
  (bonus : Reward o.Point) (mode : Mode o k)

variable [Inhabited o.Point]

def outerGroup (w : Group G) : Meter (Records o.Point) :=
  Wide.gather w.children (fun u => exteriorRun S tri ok a clear bonus w.parent u mode)

def outerLayer (g : Layer G) := Wide.gather g (outerGroup S tri ok a clear bonus mode)

def ChildLimit (u v : Patch G) (face : Y → F) (n h f H z t A C : Nat)
    (a : Sizes) (mode : Mode o k) :=
  ∃ E, (∀ q : Compact u face n o k, q.Limits a v mode A z t E) ∧
    exteriorPrice u n h f k H E + u.p.h*u.p.holes ≤ C

def OuterLimits (g : Layer G) (face : Y → F) (n h f H z t A C : Nat)
    (a : Sizes) (mode : Mode o k) :=
  ∀ w ∈ g, Fits a k h w.parent.p.h A ∧
    ∀ u ∈ w.children, Allowed a z t u mode ∧ ChildLimit u w.parent face n h f H z t A C a mode

variable {a bonus mode}

theorem outerGroup_spec (data : Costs o δ bonus a ht n h) (big : n+h+f+1 ≤ H)
    (lim : OuterLimits g face n h f H z t A C a mode) {w : Group G} (m : w ∈ g) :
    let x := outerGroup S tri ok a clear bonus mode w
    Records.Valid (score δ bonus) x.out
      (fun x y => ∃ u ∈ w.children, exterior u w.parent x y) ∧
    expense x ≤ 1+2*(3+C)*w.children.length := by
  let g := fun u => exteriorRun S tri ok a clear bonus w.parent u mode
  have run (u : Patch G) (p : u ∈ w.children) :
      Records.Valid (score δ bonus) (g u).out (exterior u w.parent) ∧ expense (g u) ≤ C := by
    obtain ⟨legal,_,price,cap⟩ := (lim _ m).2 u p
    obtain ⟨yes,c,l⟩ := exterior_spec S tri ok clear data (lim _ m).1 legal big price
    exact ⟨yes,Nat.le_trans (Nat.add_le_add c l) cap⟩
  refine ⟨Wide.records (f:=g) (r:=fun u => exterior u w.parent) (fun u p => (run u p).1),?_⟩
  rw [Nat.mul_assoc 2]
  exact Wide.flatBound (f:=g) (fun u p => (run u p).2)

def outerFee (C m n : Nat) := gatherFee 1 (2*(3+C)) m n

theorem outerLayer_spec (data : Costs o δ bonus a ht n h) (big : n+h+f+1 ≤ H)
    (div : Refines r L d D g) (lim : OuterLimits g face n h f H z t A C a mode) :
    let x := outerLayer S tri ok a clear bonus mode g
    Records.Valid (score δ bonus) x.out (separate g) ∧
      expense x ≤ outerFee C (parents g).length (children g).length := by
  have run := fun w p => outerGroup_spec S tri ok clear data big lim (w:=w) p
  let f := outerGroup S tri ok a clear bonus mode
  have r := Wide.records (xs:=g) (f:=f)
    (r:=fun w x y => ∃ u ∈ w.children, exterior u w.parent x y) (fun w p => (run w p).1)
  refine ⟨r.mono (fun _ _ e => boundary div e),?_⟩
  rw [parent_len,children_len]
  exact Wide.gatherBound (f:=f) (u:=fun w => w.children.length) (fun w p => (run w p).2)

end Diameter.Carve
