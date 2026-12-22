module
public import Reach.RouteDirectory

@[expose] public section

/-! Phase semantics with complete rebuilds. A state need not distinguish different initial choices of loops. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

structure State (n : Nat) where
  order : List (Key n)
  history : List (Op n)

namespace State

variable {S T : State n}

def inv (S : State n) (D : Graph n) :=
  S.history.length < radius n ∧
    ∃ G, planar G ∧ sequence G S.order ∧ D = current G S.history

def ok (S : State n) := ∃ D, S.inv D

noncomputable def select (P : PredV (List (Key n))) : List (Key n) :=
  open Classical in if h : ∃ L, P L then Classical.choose h else []

noncomputable def arrange (G : Graph n) := select (sequence G)

noncomputable def start (G : Graph n) : State n := ⟨arrange G,[]⟩

theorem start_inv (h : planar G) : (start G).inv G := by
  have k := ordered h
  refine ⟨radius_pos _,G,h,?_,(current_empty G).symm⟩
  change sequence G (arrange G)
  rw [arrange,select,dite_eq_left k]
  exact Classical.choose_spec k

theorem arrange_congr (h : base G = base D) : arrange G = arrange D := by
  have e : sequence G = sequence D := by funext L; unfold sequence; rw [h]
  exact congrArg select e

def rebuild (S : State n) (o : Op n) :=
  o.kind ≠ .ask ∧ radius n ≤ S.history.length + 1

noncomputable def next (S : State n) (o : Op n) : State n :=
  open Classical in
  if o.kind = .ask then S else
    if rebuild S o then start (after (current (raw S.order) S.history) o)
    else ⟨S.order,o::S.history⟩

noncomputable def bit (p : Prop) : Nat := open Classical in if p then 1 else 0

noncomputable def reply (S : State n) (o : Op n) : Nat :=
  bit (o.kind = .ask ∧ Path (current (raw S.order) S.history) o.a o.b)

theorem base_after (s : sequence G L) (H : List (Op n)) (o : Op n) :
    base (after (current (raw L) H) o) = base (after (current G H) o) := by
  rw [raw_base s]
  funext x y; apply propext
  cases e : o.kind <;> simp only [after,e,base,current,add,remains] <;> grind

theorem next_inv (q : S.inv D) (a : planar (after D o)) : (S.next o).inv (after D o) := by
  by_cases e : o.kind = .ask
  · rw [next,ite_eq_left e,after,e]; exact q
  obtain ⟨_,G,k,z,rfl⟩ := q
  rw [next,ite_eq_right e]
  by_cases w : rebuild S o
  · have t : start (after (current (raw S.order) S.history) o) =
        start (after (current G S.history) o) :=
      congrArg (fun L => State.mk L []) (arrange_congr (base_after z _ _))
    rw [ite_eq_left w,t]
    exact start_inv a
  rw [ite_eq_right w]
  exact ⟨Nat.lt_of_not_ge (fun g => w ⟨e,g⟩),G,k,z,(current_cons _ _ _).symm⟩

theorem reply_spec (q : S.inv D) (o : Op n) : Model.answer D o (S.reply o) := by
  obtain ⟨_,G,k,z,rfl⟩ := q
  intro e
  simp only [reply,e,raw_base z,walk_current,true_and]
  unfold bit; split <;> simp_all

theorem reply_eq (s : S.ok) (t : T.ok) (u : S.history = T.history)
    (a : sameRoutes S.order T.order o) (w : observed S.order T.order S.history o) :
    S.reply o = T.reply o := by
  obtain ⟨_,_,G,_,g,_⟩ := s
  obtain ⟨_,_,D,_,d,_⟩ := t
  by_cases e : o.kind = .ask
  · simp only [reply,e,true_and,raw_base g,raw_base d,←u,walk_current,same_answer g d a w e]
  simp [reply,e]

theorem ok.count (s : S.ok) : S.history.length < radius n := s.choose_spec.1

theorem rebuild_iff (h : S.history = T.history) : S.rebuild o ↔ T.rebuild o := by
  simp only [rebuild,h]

end State

end Reach.Snapshot
