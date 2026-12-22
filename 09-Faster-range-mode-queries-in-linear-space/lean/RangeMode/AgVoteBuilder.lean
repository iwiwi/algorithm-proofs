module

public import RangeMode.AgPathRate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Ladder

def BuildsPaths (t : Band.Params → Tape) :=
  ∀ {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat} {j : I → Nat},
    Scoring e a A → Know e j → (∀ i, j i≤(a i).u) →
    Writes e (fun i => ((a i).course (j i)).lc) (fun i => ((a i).course (j i)).table (A i))
      (fun i => t (a i) (j i)) (fun i => buildSpace (a i))

def BuildsVotes (t : Band.Params → Tape) :=
  ∀ {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat} {j : I → Nat},
    Scoring e a A → Know e j → (∀ i, j i≤(a i).u) →
    Writes e (fun i => ((a i).level (j i)).size (A i))
      (fun i => ((a i).level (j i)).write (A i))
      (fun i => t (a i) (j i)) (fun i => buildSpace (a i))

variable {t v : Band.Params → Tape}

theorem course_build : BuildsPaths courseTime := by
  intro I e a A j p hj hi
  exact ((p.course hj hi).table p.toDataset).space
    (fun _ => Nat.mul_le_mul_right _ (by decide : 32≤2^58))

theorem build_layers (hp : BuildsPaths t) (hv : BuildsVotes v) :
    BuildsLayers (fun a j => t a j+v a j) := by
  intro I e a A j p hj hi
  have hu := hp p hj hi
  rw [show (fun i => ((a i).course (j i)).lc)=(fun i => ((a i).level (j i)).p.z.lc) by
    funext i; rw [levelCourse _ _ (hi i)],
    show (fun i => ((a i).course (j i)).table (A i))=
      (fun i => ((a i).level (j i)).p.z.table (A i)) by
        funext i; rw [levelCourse _ _ (hi i)]] at hu
  exact hu.append (hv p hj hi)

theorem simple_votes (h : BuildsVotes v) (hv : affordable v) :
    Simple (fun _ => True) :=
  (course_rate.add hv).done (build_layers course_build h)

end RangeMode.AG
