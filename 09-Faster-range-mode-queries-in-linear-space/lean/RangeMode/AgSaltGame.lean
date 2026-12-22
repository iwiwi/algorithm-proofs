module

public import RangeMode.AgJobData

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {u : I → Tint.Family}
  {j k : I → Nat} {s : I → Tape}

def FamilyPlan.assignment (h : FamilyPlan e a j u) (i : I) :=
  Tint.make (h.kit i) (issueCount (a i))
    (Tint.blend (h.kit i) (issueCount (a i)) (u i).raw)

def FamilyPlan.salts (h : FamilyPlan e a j u) (i : I) := (h.catalog i).salts (u i)

theorem FamilyPlan.saltBoard (h : FamilyPlan e a j u) : GameBoard e a h.assignment :=
  ⟨h.toScalars,fun _ => rfl,fun _ => rfl,fun i => congrArg (· ^ 4) (a i).binsZ,
    fun _ => Nat.le_of_eq (binSeeds _),h.binSeeds,
    fun i x _ k _ s _ => (((u i).raw x).job (h.kit i) (h.mods i)).ceiling _ k s⟩

theorem FamilyPlan.saltGame (h : FamilyPlan e a j u) (r : Routes e a u)
    (m : Moduli e a h.mods) : Balloting e a h.assignment := by
  refine ⟨h.saltBoard,?_⟩
  intro J g f k hf hk hi
  have v := h.pull hf
  refine ⟨v.saltBoard,hk,fun i => Nat.le_of_lt (hi i),
    fun i x hx d hd => v.saltBoard.fits i x hx (k i) (hi i) d hd,?_⟩
  intro K b w x d hw hx hu hd hl
  have hh := hf.trans hw
  have p := h.pull hh
  have y := p.raw (r.pull hh) hx hu
  exact p.localCost (p.job y (m.pull hh)) (hk.pull hw) (fun _ => hi _) hd hl

structure Salts (e : Env I) (a : I → Band.Params) (s : I → Tape) : Prop where
  salt : Instant e s
  valid : ∀ i k, s i k<(a i).bins.seeds

theorem Salts.pull (h : Salts e a s) (hf : Refines e g f) :
    Salts g (fun i => a (f i)) (fun i => s (f i)) :=
  ⟨h.salt.pull hf,fun _ => h.valid _⟩

theorem FamilyPlan.saltTable (h : FamilyPlan e a j u)
    (l : GameLog e h.assignment (fun i => (a i).bins.groups)) :
    Salts e a h.salts := by
  refine ⟨⟨?_⟩,fun i k => (h.assignment i).game.seed_lt _⟩
  intro J g f k hf hk
  have v := h.pull hf
  exact (l.pull hf).earlier v.saltBoard (hk.mod v.bins.groups)
    (fun _ => Nat.mod_lt _ (a _).bins.gp)

theorem Salts.header (h : Salts e a s) (v : Scalars e a) :
    Writes e (fun i => (a i).bins.groups) (fun i j => (s i j : Int))
      (fun i => surveyWork (a i)) k := by
  refine (Writes.constant v.bins.groups ⟨?_⟩).mono
    (fun i => Nat.le_trans (groups_d _) (Nat.le_trans (a i).dq
      (Nat.le_trans (a i).QW (surveyW _))))
  exact fun hf hk _ => (h.salt.pull hf).atKey hk

end RangeMode.AG
