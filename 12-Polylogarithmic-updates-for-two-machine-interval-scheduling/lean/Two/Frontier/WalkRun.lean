module
public import Two.Frontier.WalkAt

@[expose] public section
namespace Two.Walk
open Orchard

variable {a : Walk} {f : Orchard} {x : Deck} {t : Token} {l r : Orchard}

theorem next_leaf (a : Walk) (x : Deck) (t : Token) :
    a.next (leaf x t) = leaf (a.send (a.bottom x t)) (a.token t) := by
  rw [next,run]; rfl

theorem next_node (a : Walk) (x : Deck) (l r : Orchard) :
    a.next (node x l r) = node (a.send (a.trans (node x l r)))
      ((a.kid false).next l) ((a.kid true).next r) := by
  rw [trans,next,run]; rfl

theorem newScore_node (a : Walk) (x : Deck) (l r : Orchard) :
    a.newScore (node x l r)=(a.next (node x l r)).own a.dst a.e +
      (a.kid false).newScore l+(a.kid true).newScore r := by
  rw [newScore,next_node,score]; rfl

theorem oldScore_node (a : Walk) (x : Deck) (l r : Orchard) :
    a.oldScore (node x l r)=(node x l r).own a.src a.d +
      (a.kid false).oldScore l+(a.kid true).oldScore r := by
  rw [oldScore,score]; rfl

theorem finish_leaf (v : a.Valid (leaf x t)) : a.Finished (leaf x t) := by
  have p := v.low
  refine ⟨?_,p.changed v,p.invoices,?_⟩
  · have g := v.good
    rw [Good] at g
    have u := (p.changed v).width
    change (a.next (leaf x t)).head.width = a.d.renew x.width a.k a.w.mass at u
    rw [←g.2.2.2.2,next_leaf] at u
    have c := p.crown v
    rw [next_leaf] at c
    rw [next_leaf,Good]
    exact ⟨c,g.2.1,v.pin.1,v.pin.2,u.symm⟩
  have q := p.charge
  rw [next_leaf] at q
  rw [oldScore,newScore,next_leaf,score,score]
  exact q

theorem in_branch (p : a.Assembled (node x l r)) :
    a.oldScore (node x l r)+(a.run (node x l r)).fee+
      (a.kid false).newScore l+(a.kid true).newScore r ≤
    a.newScore (node x l r)+(a.kid false).oldScore l+(a.kid true).oldScore r := by
  have q := p.charge
  rw [oldScore_node,newScore_node]
  omega

theorem finish_node (v : a.Valid (node x l r))
    (s : (a.kid false).Finished l) (u : (a.kid true).Finished r) :
    a.Finished (node x l r) := by
  have p := v.high s u
  refine ⟨?_,p.changed v,p.invoices,?_⟩
  · have q := p.crown v
    have g := v.good
    rw [Good] at g
    rw [next_node] at q
    rw [next_node,Good]
    exact ⟨q,g.2.1,s.good,u.good⟩
  have := in_branch p
  have := s.money
  have := u.money
  omega

theorem Valid.finish (v : a.Valid f) : a.Finished f := by
  induction f generalizing a with
  | leaf => exact finish_leaf v
  | node x l r i j =>
    have g := v.good
    rw [Good] at g
    exact finish_node v (i (v.kid g.2.1 false)) (j (v.kid g.2.1 true))

theorem Valid.proceed (v : a.Valid f) : a.Assembled f := by
  cases f with
  | leaf => exact v.low
  | node x l r =>
    have g := v.good
    rw [Good] at g
    exact v.high (v.kid g.2.1 false).finish (v.kid g.2.1 true).finish

theorem Valid.credit (v : a.Valid f) : (a.run f).fee ≤ a.paid f :=
  Nat.le_sub_of_add_le' v.finish.money

theorem Valid.renew (v : a.Valid f) :
    (a.next f).head.width=a.d.renew f.head.width a.k a.w.mass := v.finish.change.width

end Two.Walk
