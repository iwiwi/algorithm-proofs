module

public import RangeMode.AgRawTerm

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Balance

variable {I : Type} {e : Env I} {a : I → Band.Params}
  {u : I → Tint.Family} {j k : I → Nat}

def FamilyPlan.catalog (h : FamilyPlan e a j u) (i : I) :=
  ((a i).strip (j i) (h.valid i)).cat

def FamilyPlan.kit (h : FamilyPlan e a j u) (i : I) := (h.catalog i).p

def FamilyPlan.draft (h : FamilyPlan e a j u) (i : I) :=
  Tint.draft (h.kit i) (issueCount (a i)) (u i).raw

def FamilyPlan.mods (h : FamilyPlan e a j u) (i : I) := (h.catalog i).mods (u i)

theorem FamilyPlan.stats (h : FamilyPlan e a j u) : KitStats e h.kit := by
  refine ⟨h.bins,h.room.two.mul h.position (h.logWord ?_)⟩
  intro i
  have := h.valid i; have := (a i).distance; have := (a i).ord
  change 2*j i≤(a i).q+(a i).b; omega

theorem FamilyPlan.modLegal (h : FamilyPlan e a j u) (i : I) :
    Tint.Legal (h.kit i) (h.mods i) := Tint.legal _ _ _

theorem FamilyPlan.termBound (h : FamilyPlan e a j u) (i : I) (x k d : Nat) :
    (h.draft i).value x k d≤(h.draft i).cap := by
  change _ ≤(a i).bins.Z^4
  rw [(a i).binsZ]
  exact term_bound (a i) ((u i).raw x) k d

theorem FamilyPlan.draftBoard (h : FamilyPlan e a j u) : GameBoard e a h.draft :=
  ⟨h.toScalars,fun _ => rfl,fun _ => rfl,fun i => congrArg (· ^ 4) (a i).binsZ,
    fun _ => floor_size _,h.floorChoice,fun i x _ k _ d _ => h.termBound i x k d⟩

theorem FamilyPlan.voteMod (h : FamilyPlan e a j u) (r : Routes e a u)
    (hk : Know e k) (hi : ∀ i, k i≤(a i).bins.groups) :
    Ballot e a h.draft k := by
  refine ⟨h.draftBoard,hk,hi,fun i x _ d _ => h.termBound i x (k i) d,?_⟩
  intro J g f x d hf hx hu hd hw
  exact ((h.pull hf).raw (r.pull hf) hx hu).term (hk.pull hf) (fun _ => hi _) hd hw

theorem FamilyPlan.modGame (h : FamilyPlan e a j u) (r : Routes e a u) :
    Balloting e a h.draft :=
  ⟨h.draftBoard,fun hf hk hi => (h.pull hf).voteMod (r.pull hf) hk
    (fun _ => Nat.le_of_lt (hi _))⟩

theorem FamilyPlan.lastChoice (h : FamilyPlan e a j u) (r : Routes e a u)
    (l : GameLog e h.draft (fun i => (a i).bins.groups)) :
    Eval e (fun i => (h.draft i).game.seed (a i).bins.groups)
      (fun i => issueWork (a i) 32) :=
  (h.voteMod r h.bins.groups (fun _ => Nat.le_refl _)).seed l.state

end RangeMode.AG
