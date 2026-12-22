module
public import Reach.ClockInside

@[expose] public section

/-! Exactly three kinds of ranked dart occurrences occur. Two directions of a tree edge use different events. Return heads use interior slots. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

variable {B : State} {H : Wave.Arcs} {side : Back A E → Bool} {k : Rank}

inductive Occ (A : State) (E : Wave.Arcs) (B : State) (s : Back A E → Bool) :
    Nat → Nat → Nat → Prop where
  | down (a : Branch A E) : Occ A E B s (src a) (dst a) (first B (target a))
  | up {x y : Nat} : child A x y → Occ A E B s y x (last B (real y))
  | incoming {e : Back A E} {x : Nat} : stemOf e x →
      Occ A E B s (head e) (tail e) (insert B (s e) (real x) (bud e))

namespace Timed
variable (q : Timed A E B side k)
include q

theorem child_pos (g : View A E) (d : child A x y) : k x y = first B (real y) := by
  have m := q.begin (tree E d)
  rw [g.tree_id] at m; exact m

theorem tip_pos (e : Back A E) : tip k e = first B (bud e) := by
  have m := q.begin (twig e)
  rw [bud_addr] at m; exact m

theorem at_arc (g : View A E) (v : plain E x y) : Occ A E B side x y (k x y) := by
  by_cases t : forestG A x y
  · rcases t with d|d
    · rw [q.child_pos g d,←g.tree_id d]
      exact .down (tree E d)
    rw [q.exit d]; exact .up d
  rcases Nat.le_total (pre A y) (pre A x) with m|m
  · let e : Back A E := ⟨(x,y),g.turn_back v t m⟩
    change Occ A E B side x y (position k (twig e))
    rw [q.begin]; exact .down (twig e)
  let e : Back A E := ⟨(y,x),g.turn_back (g.symmetric v) (fun p => t p.symm) m⟩
  obtain ⟨z,a,b,_⟩ := g.stem e
  change Occ A E B side x y (plug k e)
  rw [q.enter ⟨a,b⟩]
  exact .incoming (e:=e) ⟨a,b⟩
end Timed

namespace Second
variable (t : Second A E B H)
include t

theorem bias_inj (h : bias B (bud e) = bias B (bud f)) : e=f := by
  apply bud_inj
  apply t.forest.distinct (t.bud_live e) (t.bud_live f)
  have := t.stamp e; have := t.stamp f
  unfold bias at h
  omega

theorem first_inj (h : first B (target a) = first B (target b)) : a=b := by
  have eq := (Slots.equal (Nat.le_refl _) (Nat.le_refl _) h).1
  exact t.g.target_inj (t.forest.distinct (t.edge _).1 (t.edge _).1 eq)

theorem last_inj (p : child A x y) (q : child A u v)
    (h : last B (real y) = last B (real v)) : y=v ∧ x=u := by
  have eq := (Slots.equal (Nat.zero_le _) (Nat.zero_le _) h).1
  have z := real_inj (t.forest.post_diff (t.nodes p.1) (t.nodes q.1) eq)
  subst v; exact ⟨rfl,p.2.1.symm.trans q.2.1⟩

omit t in
theorem disjoint_first (_t : Second A E B H) (a : Branch A E) (e : Back A E) (x : Nat) (s : Bool) :
    first B (target a) ≠ insert B s x (bud e) :=
  fun l => Nat.ne_of_lt Slots.bias_lt (Slots.equal (Nat.le_refl _) Slots.bias_cap l).2.symm

theorem disjoint_last (y : Nat) (e : Back A E) (x : Nat) (s : Bool) :
    last B y ≠ insert B s x (bud e) :=
  fun l => Nat.ne_of_lt (Slots.bias_pos (t.stamp e)) (Slots.equal (Nat.zero_le _) Slots.bias_cap l).2

omit t in
theorem disjoint (x y : Nat) (B : State) : first B x ≠ last B y :=
  fun l => Nat.succ_ne_zero _ (Slots.equal (Nat.le_refl _) (Nat.zero_le _) l).2

end Second

end Reach.DF
