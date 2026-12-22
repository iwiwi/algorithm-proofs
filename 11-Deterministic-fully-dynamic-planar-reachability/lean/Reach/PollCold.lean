module
public import Reach.PollLookup

@[expose] public section

/-! Implementation of the complete persistent picture at phase creation, including all lookup dictionaries, geometry and signed summaries. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

abbrev Fixed := Maps × Tree Rails.Kit × Rails.Bank
abbrev State := Fixed × Rails.Overlay

def tags (g : Source) := Apex.marks g (period g.n)
def permanent (g : Source) : Fixed :=
  (dictionary g,Rails.deck (Apex.rows g) (tags g) (period g.n) (height g.n),
    batch g (period g.n) (height g.n))

def active (g : Source) (L : List Cmd) :=
  ledger g (period g.n) (period g.n) (eighth g.n) (height g.n) L

def snapshot (g : Source) (L : List Cmd) : State := (permanent g,active g L)
def archive : Picture State := fun g H => snapshot g (H.map showOp)

theorem open_mask (q : Quick Γ (fun i => dictionary (G i))) :
    Access Γ (fun i => mask (G i) []) :=
  mask_access (L:=fun _ => []) q ((leaf _).pair (empty _))

theorem fixed_cost : Makes cold permanent coldCost := by
  have y := make_dictionary.pair (Apex.cold_init (quick_period cold_n))
  apply y.join
  intro J Δ π p v
  have l := Soft.reindex p Apex.rows_cost
  have r := p.get cold_n
  have t := Rails.build_initial (f:=fun i => mask (π i) []) v.second.first v.second.second (quick_period r) (quick_height r)
    (l.bound r.bound) (tiny_height r) (fun i => ready (π i) (period_pos _)) (open_mask v.first)
  exact (v.first.cost _).pair (t.slow l)

theorem cold_start : Makes cold (fun g => archive g []) coldCost :=
  fixed_cost.pair ((leaf cold).cost _)

theorem cached (q : Quick Γ (fun i => permanent (G i))) :
    Rails.Cache Γ (fun i => Apex.rows (G i)) (fun i => tags (G i))
      (fun i => period (G i).n) (fun i => period (G i).n) (fun i => height (G i).n) :=
  ⟨fun _ => ready _ (period_pos _),q.second.first⟩

end
end Reach.Poll
