module
public import Two.Frontier.WalkRun

@[expose] public section
namespace Two.Orchard

def allowance (c : Zone) (d : Agenda) (x : Deck) :=
  amp c.H 37 2 (x.width 1)+amp c.H 18 0 (group c.H c.level (d.age x.width 1))

variable {c : Zone} {d : Agenda} {f l r : Orchard} {x : Deck}

theorem allotted (v : (node x l r).Crown c d) (u : 0<c.h) :
    allowance (c.kid false) d l.head + allowance (c.kid true) d r.head ≤ allowance c d x := by
  have y := v.loc
  have a : l.head.width 1+r.head.width 1≤x.width 1 :=
    y.state.charge 1 (Nat.le_refl _) y.live.positive
  have j : d.age l.head.width 1+d.age r.head.width 1≤d.age x.width 1 :=
    (Agenda.Valid.split y.state.charge 1).2
  have b := Nat.le_trans (group_sum c.H c.rank j) (y.large.groupStep c.tag c.rank _)
  change _≤group c.H c.level (d.age x.width 1) at b
  unfold allowance
  rw [Zone.kidRank u,Zone.kidRank u,show (c.kid false).H=c.H from rfl,
      show (c.kid true).H=c.H from rfl]
  have := amp_sum c.H 37 2 a
  have := amp_sum c.H 18 0 b
  omega

theorem Good.bound (v : f.Good c d) :
    f.score c d ≤ (c.h+1)*allowance c d f.head := by
  have g : f.own c d ≤ allowance c d f.head := v.crown.loc.bill
  induction f generalizing c with
  | leaf =>
    rw [score]
    exact Nat.le_trans g (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | node x l r il ir =>
    rw [Good] at v
    have a := il v.2.2.1 v.2.2.1.crown.loc.bill
    have b := ir v.2.2.2 v.2.2.2.crown.loc.bill
    have u := v.2.1
    rw [Zone.height u] at a b
    have y := Nat.mul_le_mul_left c.h (allotted v.1 u)
    rw [Nat.mul_add] at y
    rw [score,Nat.succ_mul,head]
    rw [head] at g
    omega

end Two.Orchard

namespace Two.Agenda

theorem Next.accumulate {H k : Nat} {d e : Agenda} (h : Next H d e k)
    (x : Sizes) (a : Nat) :
    (d.renew x k a) 1=x 1 ∧ e.after (d.renew x k a) 1=d.after x 1+a := by
  exact ⟨renew_at _ _ _ h.start,h.added x a h.start⟩

end Two.Agenda
