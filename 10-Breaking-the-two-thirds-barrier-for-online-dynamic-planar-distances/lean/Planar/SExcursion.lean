module
public import Planar.SPlanData

@[expose] public section

namespace Planar.SCPU.CutPlan
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical
variable (u : CutPlan)

noncomputable def advance (j : Bool) := if h : u.done then u else u.child h j
noncomputable def walk : List Bool → CutPlan
  | [] => u
  | j::xs => (walk xs).advance j

theorem walk_cap {h m : Nat} (a : u.b.Cap h m) (xs) : (u.walk xs).b.Cap h m := by
  induction xs with
  | nil => exact a
  | cons j xs ih =>
    rw [walk,advance]
    split
    · exact ih
    · exact ih.sub _

theorem same (xs) : (u.walk xs).d = u.d ∧ (u.walk xs).t = u.t := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons j xs ih =>
    rw [walk,advance]
    split <;> exact ih

def cost := 2*2^u.rank-1
theorem cost_pos : 1 ≤ u.cost := by unfold cost;have := Nat.two_pow_pos u.rank;omega

theorem pay (h : ¬u.done) :
    1+(u.child h false).cost+(u.child h true).cost ≤ u.cost := by
  have step (j : Bool) : 2*2^(u.child h j).rank ≤ 2^u.rank := by
    rw [Nat.mul_comm,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (u.decrease h j)
  have := step false
  have := step true
  have := Nat.two_pow_pos (u.child h false).rank
  have := Nat.two_pow_pos (u.child h true).rank
  unfold cost
  omega

end Planar.SCPU.CutPlan

namespace Planar.SCPU.Ctx
open scoped Classical
open QCircuit QCircuit.Layout QPiece Cell
variable {I : Type} {G : Ctx I} {u : I → CutPlan}

abbrev ToCut (u : I → CutPlan) := {i // (u i).test = true}
abbrev ToFinish (u : I → CutPlan) := {i // (u i).test = false}

theorem unfit (i : ToCut u) : ¬(u i).done := of_decide_eq_true i.property
theorem ready (i : ToFinish u) : (u i).done :=
  Classical.byContradiction (of_decide_eq_false i.property)

theorem PlanData.recurse (p : G.PlanData u) (env : ∀ i, G.env i = (u i).input)
    (child : Bool → ToCut u → I)
    (same : ∀ j i, G.size (child j i) = G.size i)
    (step : ∀ j i, u (child j i) = (u i).child (unfit i) j) :
    G.Fast (fun i => (u i).make.store) := by
  let L := child false
  let R := child true
  have cost : G.Small (fun i => (u i).cost) :=
    ((Small.const G 2).mul p.work).le (fun _ => Nat.sub_le ..)
  refine Paid.quick (fork (t:=fun i => (u i).cost) p.test L R ?_ ?_ ?_
    (fun i => ⟨same false i,same true i⟩) ?_ (fun _ => CutPlan.cost_pos _)) cost
  · have a := p.pull (Access.use G (Subtype.val : ToCut u → I))
    exact ((a.child unfit false).store.pair (a.child unfit true).store).same
      (by intro i;rw [env,env];unfold L R;rw [step,step])
  · have a := p.pull (Access.use G (Subtype.val : ToFinish u → I))
    exact ((Collected.single a.board).store a.board).same (by intro i;rw [(u i).stop (ready i)])
  · let X (i : ToCut u) := pair (u (L i)).make.store (u (R i)).make.store
    have a := p.pull (extend_access G Subtype.val X)
    exact a.assemble unfit
      ((localVal _ X).left.same (by intro i;dsimp only [X,hd,L];rw [step]))
      ((localVal _ X).right.same (by intro i;dsimp only [X,tl,R];rw [step]))
  · intro i;dsimp only [L,R];rw [step,step];exact CutPlan.pay _ _

theorem PlanData.construct (p : G.PlanData u) : G.Fast (fun i => (u i).make.store) := by
  let J := I × List Bool
  let r : J → I := Prod.fst
  let plan (j : J) := (u j.1).walk j.2
  let H := (G.use r).shift (fun j => (plan j).input)
  have h : H.PlanData plan := by
    obtain ⟨m,c,a⟩ := p.board.cap
    refine PlanData.restore H.here (h:=fun j => (u j.1).b.p.h) (m:=fun j => m j.1)
      (p.board.few_h.use r) (c.use r) (fun j => (u j.1).walk_cap (a _) j.2) ?_ ?_
    · exact Count.mono (p.d.2.use r) (fun j => Nat.le_of_eq ((u j.1).same j.2).1)
    · exact Count.mono (p.t.2.use r) (fun j => Nat.le_of_eq ((u j.1).same j.2).2)
  let go (b : Bool) (i : ToCut plan) : J := (i.val.1,b::i.val.2)
  have q := h.recurse (fun _ => rfl) go (fun _ _ => rfl) (by
    intro b i
    change (plan i.val).advance b = _
    rw [CutPlan.advance,dite_eq_right (unfit i)])
  have t : Access H G (fun i => (i,[])) := ⟨fun _ => rfl,p.store⟩
  exact q.pull t

theorem PlanData.divide (p : G.PlanData u) :
    G.Collected (b:=fun i => (u i).b) (fun i => (u i).make) := p.collected p.construct

end Planar.SCPU.Ctx
