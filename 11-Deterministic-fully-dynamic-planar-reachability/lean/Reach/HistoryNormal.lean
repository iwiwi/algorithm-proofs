module
public import Reach.HistoryReset

@[expose] public section

/-! Computing the normal branch includes decrementing the countdown, retaining the starting graph and consing the new command. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}
variable {P R : Nat → Nat} [Store X] {V : Picture X}

variable {s : bounded id P} {v : Fits P V} {π : I → Call P}

theorem answer_pack (e : ∀ i, (π i).op.kind = .ask)
    (z : Makes Γ (fun i => (π i).answer) (fun i => R (π i).size)) :
    Makes Γ (fun i => reply V (π i)) (fun i => effort R (π i)) := by
  have c := (constant Γ 0).cost (fun i => R (π i).size)
  apply ((c.pair (z.pair c)).eq (g:=fun i => reply V (π i))
    (by intro i; rw [reply,ite_eq_left (e i)]; rfl)).relax
  intro i; rw [effort,ite_eq_left (e i)]; exact Nat.le_refl _

theorem edit_pack (u : Link (warm v s) Γ π)
    (y : ∀ i, (π i).op.kind ≠ .ask) (e : ∀ i, ¬(π i).last)
    (z : Makes Γ (fun i => V (π i).start ((π i).op::(π i).log)) (fun i => R (π i).size)) :
    Makes Γ (fun i => reply V (π i)) (fun i => effort R (π i)) := by
  unfold Call.last at e
  let m := fun i => R (π i).size
  have h := u.get (warm_read v s)
  have age := h.first.first.sub (constant _ 1)
  have ext := h.second.cons h.first.second.second.first
  have init := h.first.second.first
  have c := (constant Γ 0).cost m
  have new := (age.cost m).pair ((init.cost m).pair ((ext.cost m).pair z))
  apply ((c.pair (c.pair new)).eq (g:=fun i => reply V (π i)) ?_).relax
  · intro i; rw [effort,ite_eq_right (y i),ite_eq_right (e i)]; exact Nat.le_refl _
  intro i
  dsimp only
  rw [reply,ite_eq_right (y i),ite_eq_right (e i)]
  have w : P (π i).start.n - (π i).log.length - 1 = P (π i).start.n - ((π i).op::(π i).log).length :=
    by rw [List.length_cons,Nat.sub_sub]
  change Alg.put ((0:Nat),(0:Nat),P (π i).start.n - (π i).log.length - 1,_) = _
  rw [w]; rfl

def Query (Γ : Env (Call P)) (R : Nat → Nat) :=
  Makes (Γ.on asking) (fun i => i.val.answer) (fun i => R i.val.size)
def Edit (Γ : Env (Call P)) (R : Nat → Nat) (V : Picture X) :=
  Makes (Γ.on editing) (fun i => V i.val.start (i.val.op::i.val.log)) (fun i => R i.val.size)

theorem normal (sc : Scale a b P R k) (v : Fits P V)
    (length : ∀ f : Source, f.raw.length ≤ 7*f.n)
    (q : Query (warm v (ScalePeriod sc)) R)
    (h : Edit (warm v (ScalePeriod sc)) R V) :
    Makes (warm v (ScalePeriod sc)) (reply V) (effort R) := by
  let Γ := warm v (ScalePeriod sc)
  apply (fast_ask v (ScalePeriod sc)).test
  · let P₁ (j : Call P) := decide (j.op.kind = .ask) = true
    let Δ := Γ.on P₁
    have a (j : Subtype P₁) : j.val.op.kind = .ask := of_decide_eq_true j.property
    apply answer_pack a
    exact restrict (Δ:=Δ) (Γ:=Γ.on asking) (fun j => ⟨j.val,a j⟩) (fun _ => rfl) (identity _) q
  let P₁ (j : Call P) := decide (j.op.kind = .ask) = false
  have a (j : Subtype P₁) : j.val.op.kind ≠ .ask := of_decide_eq_false j.property
  apply ((fast_last v (ScalePeriod sc)).on P₁).test
  · exact fast_end sc v _ ((Link.under Γ P₁).sub _) (fun i => a i.val)
      (fun i => by unfold Call.last; exact of_decide_eq_true i.property) length
  let P₂ (j : Subtype P₁) := decide (j.val.log.length+1 = P j.val.size) = false
  let Δ := (Γ.on P₁).on P₂
  have l (j : Subtype P₂) : ¬j.val.val.last := by
    unfold Call.last; exact of_decide_eq_false j.property
  apply edit_pack ((Link.under Γ P₁).sub P₂) (fun i => a i.val) l
  exact restrict (Δ:=Δ) (Γ:=Γ.on editing)
    (fun j => ⟨j.val.val,a j.val,l j⟩) (fun _ => rfl) (identity _) h

end Reach.Process
