module
public import Reach.ChosenReserve

@[expose] public section

/-! Every fixed face except the base has one stored lower neighbor. These choices determine the arborescence on the quotient. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}
variable {f prev : V → V} {tag : V → E} {T : Options} {A : DF.State} {D : Tree Nat}
  {G : Items} {l : V → Nat}

def up (f prev : V → V) (r : V) : Rel V :=
  fun x y => over f r y ∧ x = f (prev y)

structure Above (d : Ends V E) (L : List E) (l : V → Nat) (r : V)
    (f prev : V → V) (tag : V → E) : Prop where
  edge : ∀ x, over f r x → tag x ∈ L ∧ joins d (tag x) x (prev x) ∧ l (prev x)+1=l x

theorem of_prior
    (a : Selections d L v u (fun x y => prior D A x y = true) (over f r) T prev tag) :
    Above d L (Distance.level D ∘ v) r f prev tag := by
  constructor
  intro x h
  obtain ⟨m,k,g⟩ := a.sound _ h
  exact ⟨m,k,of_decide_eq_true (Bool.and_eq_true_iff.mp g).2⟩

namespace Above
variable (a : Above d L l r f prev tag) (q : Setup (whole d L) l f R)
include a

theorem names : Tag.Valid d L (up f prev r) f (fun t => tag t.2) := by
  rintro x y ⟨m,rfl⟩
  obtain ⟨t,u,_⟩ := a.edge _ m
  refine ⟨t,?_⟩
  change joins _ (tag y) _ _
  rcases u with h|h
  · exact .inr (by simp [Tag.lift,h,m.1])
  exact .inl (by simp [Tag.lift,h,m.1])

include q

theorem strict (t : up f prev r x y) : l x < l y := by
  obtain ⟨m,rfl⟩ := t
  rw [q.level]; exact Nat.le_of_eq (a.edge _ m).2.2

theorem spans (x : V) (w : f x = x) : Path (up f prev r) r x := by
  by_cases e : x=r
  · rw [e]; exact .nil
  have k : up f prev r (f (prev x)) x := ⟨⟨w,e⟩,rfl⟩
  have h := a.strict q k
  exact (spans (f (prev x)) (q.fixed _)).step k
termination_by l x
decreasing_by exact h

theorem ready (h : Levels (whole d L) r l) :
    Ready (whole d L) (up f prev r) (fun x => f x=x) l f r R := by
  refine ⟨⟨?_,q.fixed,fun _ m => m,fun x => Nat.le_of_eq (q.level x),q.fiber,?_⟩,
    guards (symmetric _ _) h q⟩
  · refine ⟨h.noOther _ ((q.level _).trans h.root),h.root,?_,fun _ _ z => a.strict q z,
      fun _ _ _ y z => y.2.trans z.2.symm,a.spans q⟩
    rintro _ _ ⟨m,rfl⟩
    exact ⟨q.fixed _,m.1⟩
  rintro _ y ⟨m,rfl⟩
  obtain ⟨g,h,_⟩ := a.edge y m
  exact ⟨prev y,y,⟨_,g,h⟩,rfl,m.1⟩

end Above

theorem up_iff : Tag.listed (up f prev r) (fun t => tag t.2) e ↔ assigned (over f r) tag e :=
  ⟨fun ⟨_,y,h,k⟩ => ⟨y,h.1,k⟩,fun ⟨y,a,b⟩ => ⟨_,y,⟨a,rfl⟩,b⟩⟩

end Reach.Cotree
