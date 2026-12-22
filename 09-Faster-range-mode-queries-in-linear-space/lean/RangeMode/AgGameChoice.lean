module

public import RangeMode.AgBallot

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Balance

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {p : I → Table} {j k d : I → Nat}

abbrev GameState (e : Env I) (p : I → Table) (j : I → Nat) :=
  Access e (fun i => (p i).requests) (fun i => (p i).game.state (j i)) (fun _ => 0)

theorem Ballot.rate (h : Ballot e a p j) (u : GameState e p j)
    (hk : Know e k) (hu : ∀ i, k i<(p i).requests) :
    Know e (fun i => Balance.rate (p i).game.c ((p i).game.state (j i) (k i))) := by
  have hh : Know e (fun i => (p i).game.state (j i) (k i)) :=
    u.get (Refines.refl e) hk hu
  exact (hh.div h.maximum).pow (h.boundN (by decide : 4≤19)
    (fun i => h.rateN i (h.ok i) (hu i)))

theorem Ballot.weighted (h : Ballot e a p j) (u : GameState e p j)
    (hd : Know e d) (hw : ∀ i, d i<(p i).choices) :
    Eval e (fun i => (p i).game.weighted ((p i).game.state (j i)) (j i) (d i))
      (fun i => issueWork (a i) 25) := by
  refine (Access.sum (t:=fun i => (a i).Z^24) ?_ h.room h.requests
    (h.boundN (by decide : 7≤19) (fun i => h.weightN i (hw i)))).mono
      (fun i => scale_by _ (Nat.le_of_eq (h.req i)) (Nat.le_refl _))
  constructor
  intro J g f k hf hk hu
  have v := h.pull hf
  exact ((v.rate (u.pull hf) hk hu).eval _).mul
    (h.get hf hk hu (hd.pull hf) (fun _ => hw _))
    (v.boundN (by decide : 5≤19) (fun i => v.productN i (hu i) (hw _)))

theorem Ballot.seed (h : Ballot e a p j) (u : GameState e p j) :
    Eval e (fun i => (p i).game.seed (j i)) (fun i => issueWork (a i) 32) := by
  have hx : Access e (fun i => (p i).choices)
      (fun i => (p i).game.weighted ((p i).game.state (j i)) (j i))
      (fun i => issueWork (a i) 25) :=
    ⟨fun hf hd hw => (h.pull hf).weighted (u.pull hf) hd hw⟩
  exact (hx.argmin h.room h.count (fun i => (p i).options)).mono
    (fun i => issue_step _ (h.options i) (Nat.le_refl _))

theorem Ballot.deduction (h : Ballot e a p j) (hj : ∀ i, j i<(p i).rounds)
    (hk : Know e k) (hu : ∀ i, k i<(p i).requests) :
    Eval e (fun i => 4*(p i).game.mean (k i) (j i)) (fun i => (a i).Z^31) := by
  have hx : Access e (fun i => (p i).choices)
      (fun i => (p i).value (k i) (j i)) (fun i => (a i).Z^24) :=
    ⟨fun hf => h.get hf (hk.pull hf) (fun _ => hu _)⟩
  have ht := (hx.sum h.room h.count (h.nat (fun i => h.meanN i (hu i)))).mono
    (s:=fun i => (a i).Z^31) (fun i => step_by _ (h.options i) (Nat.le_refl _))
  have hc i := Nat.le_trans ((Table.fair (h.fits i)).cap _ (hu i) _ (hj i)) (h.cN i)
  apply ((h.lit 4 (by decide)).eval _).mul _ (h.nat hc)
  exact (ht.div (h.count.eval _)).add (h.room.one.eval _)
    (h.nat (fun i => Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<4)) (hc i)))

theorem Ballot.advance (h : Ballot e a p j) (hj : ∀ i, j i<(p i).rounds)
    (u : GameState e p j) (hs : Know e (fun i => (p i).game.seed (j i)))
    (hk : Know e k) (hu : ∀ i, k i<(p i).requests) :
    Eval e (fun i => (p i).game.state (j i+1) (k i)) (fun i => (a i).Z^31) := by
  have hv : Know e (fun i => (p i).game.state (j i) (k i)) := u.get (Refines.refl e) hk hu
  have hx := h.get (Refines.refl e) hk hu hs (fun i => (p i).game.seed_lt (j i))
  exact ((hv.eval _).sub (h.deduction hj hk hu)).add (hx.raiseZ (by decide))
    (h.nat (fun i => h.stateN i (hj i) (hu i)))

end RangeMode.AG
