module

public import RangeMode.AgPatchCodes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def patchLists {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (l : Nat) :=
  pack a.screen.listSize (fun x => a.screen.codes ((z.grid.z r).patch (a.common.P A) l x))

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {r : Bool} {l : I → Nat}

theorem Directed.lists (h : Directed e a A z r) (hl : Know e l)
    (hu : ∀ i, l i<(a i).screen.delay) :
    Writes e (fun i => (z i).grid.line) (fun i => patchLists (z i) (A i) r (l i))
      (fun i => (a i).G*edgeWork (a i) 17) (fun i => 20*(a i).W) := by
  apply Writes.times h.G (fun _ => edge_pos _ _)
  intro J g f x hf hx hi
  exact (h.pull hf).patchCodes (hl.pull hf) (fun _ => hu _) hx hi

theorem Directed.prepare (h : Directed e a A z r) :
    Writes e (fun i => (z i).grid.patchSize)
      (fun i => (z i).grid.prepare ((a i).common.P (A i)) r)
      (fun i => surveyWork (a i)) (fun i => 20*(a i).W) := by
  apply Writes.join
  · refine (h.printPairs (v:=fun i => (z i).grid.phase ((a i).common.P (A i)) r)
      9 ?_).mono (fun _ => survey_graph _ (by decide))
    intro J g f x y hf hx hi hy hl
    exact (h.pull hf).phase hx hi hy hl
  refine (Writes.times (w:=fun i => patchLists (z i) (A i) r)
    (t:=fun i => (a i).G*edgeWork (a i) 17)
    h.delayKnow (fun i => Nat.mul_pos (a i).gp (edge_pos _ _)) ?_).mono
    (fun _ => Nat.le_trans (patch_cost _) (survey_graph _ (by decide)))
  intro J g f l hf hl hu
  exact (h.pull hf).lists hl hu

end RangeMode.AG
