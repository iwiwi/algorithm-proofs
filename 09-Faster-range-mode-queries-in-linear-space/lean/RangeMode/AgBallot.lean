module

public import RangeMode.AgGameBoard

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Balance

def issueWork (a : Band.Params) (k : Nat) := issueCount a*a.Z^k

theorem issue_pos (a : Band.Params) : 0<issueCount a := by
  rw [issue_pair]; exact Nat.mul_pos a.gp a.qp

theorem issue_step (a : Band.Params) {k t n d : Nat}
    (hn : n≤a.Z^k) (ht : t≤issueWork a d) :
    steps n t≤issueWork a (k+(d+1)) := by
  apply Nat.le_trans (step_raise_mul (twoZ a) (issue_pos a) ht)
  rw [Nat.mul_comm n, issueWork, Nat.pow_add _ k,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)

theorem issue_charge (a : Band.Params) {j k : Nat} (h : j≤k) :
    issueWork a j≤issueWork a k := Nat.mul_le_mul_left _ (a.power h)

theorem issue_rounds (a : Band.Params) {k : Nat} (hk : k≤62) :
    a.B*issueWork a k≤surveyWork a := by
  rw [issueWork, issue_pair,Nat.mul_left_comm,←Nat.mul_assoc]
  exact stage_mono _ hk

theorem issue_le (a : Band.Params) {k : Nat} (hk : k≤62) :
    issueWork a k≤surveyWork a :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ a.bp) (issue_rounds a hk)

theorem issue_groups (a : Band.Params) : a.B≤issueCount a := by
  rw [issue_pair]; exact Nat.le_trans a.BQ (Nat.le_mul_of_pos_left _ a.gp)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {p : I → Table} {j k d : I → Nat}

/-- A round may be evaluated at the endpoint as well. This is needed for
the final packed modulus pair. Only strict rounds advance the state. -/
structure Ballot (e : Env I) (a : I → Band.Params) (p : I → Table) (j : I → Nat) : Prop
    extends GameBoard e a p where
  round : Know e j
  ok : ∀ i, j i≤(p i).rounds
  bound : ∀ i k, k<(p i).requests → ∀ d, d<(p i).choices →
    (p i).value k (j i) d≤(p i).cap
  get : ∀ {J : Type} {g : Env J} {f : J → I} {k d : J → Nat},
    Refines e g f → Know g k → (∀ i, k i<(p (f i)).requests) →
    Know g d → (∀ i, d i<(p (f i)).choices) →
    Eval g (fun i => (p (f i)).value (k i) (j (f i)) (d i)) (fun i => (a (f i)).Z^24)

theorem Ballot.pull (h : Ballot e a p j) (hf : Refines e g f) :
    Ballot g (fun i => a (f i)) (fun i => p (f i)) (fun i => j (f i)) :=
  ⟨h.toGameBoard.pull hf,h.round.pull hf,fun _ => h.ok _,fun _ => h.bound _,
    fun hg => h.get (hf.trans hg)⟩

theorem Ballot.costN (h : Ballot e a p j) (i : I) {k d : Nat} (hk : k<(p i).requests)
    (hd : d<(p i).choices) : (p i).value k (j i) d≤(a i).N :=
  Nat.le_trans (h.bound _ _ hk _ hd)
    (by rw [h.cap]; exact powerN _ (by decide))

theorem Ballot.productN (h : Ballot e a p j) (i : I) {k d : Nat} (hk : k<(p i).requests)
    (hd : d<(p i).choices) :
    rate (p i).game.c ((p i).game.state (j i) k)*(p i).value k (j i) d≤(a i).N^5 := by
  rw [Nat.pow_succ _ 4]
  exact Nat.mul_le_mul (h.rateN i (h.ok i) hk) (h.costN i hk hd)

theorem Ballot.weightN (h : Ballot e a p j) (i : I) {d : Nat} (hd : d<(p i).choices) :
    (p i).game.weighted ((p i).game.state (j i)) (j i) d≤(a i).N^7 := by
  rw [show 7=2+5 by decide,Nat.pow_add]
  refine Nat.le_trans (total_bound (fun k hk => h.productN i hk hd)) ?_
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq (h.req i)) (issue_N _))

theorem Ballot.meanN (h : Ballot e a p j) (i : I) {k : Nat} (hk : k<(p i).requests) :
    total (p i).choices ((p i).value k (j i))≤(a i).N := by
  have hc := h.bound i k hk
  rw [h.cap] at hc
  exact Nat.le_trans (total_bound hc)
    (Nat.le_trans (Zpower_le _ (h.options i) (Nat.le_refl _)) (powerN _ (by decide)))

end RangeMode.AG
