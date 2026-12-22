module
public import Reach.RailFringe

@[expose] public section

/-! Charge the unmarked cut to the at most three tree exits. Marked incidences of disjoint classes are paid only once. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {R C : Foil.Sheet} {o : F → F} {h : Base p d r u v j S T L H U W}

def baseFee (R : Nat) := 2*(3*(1+2*R))

namespace Base
variable (g : Base p d r u v j S T L H U W)
include g
omit [DecidableEq E] in
theorem cut_charge (nd : S.Nodup) {m : Nat} (pl : Foil.Planted p L u T m S.length)
    (l : i ∈ nodes S (layer S T k)) :
    (fringe S T k i).length ≤ mass S T k i + baseFee m := by
  obtain ⟨B,_,a,b⟩ := pl.reserve
  obtain ⟨x,t⟩ := g.key.mp l
  change idAt v S T k x = i at t
  subst i
  have jnt := b (atNode v S T k x) 3
    ((g.tower.few k x).sub (Nat.le_refl _)
      (fun e h => ⟨(g.tower.chosen e).mpr h.1,h.2⟩))
  obtain ⟨K,y,s⟩ := jnt
  let J := idAt v S T k x
  let D := (fringe S T k J).filter (fun t => !flagged T t)
  have h : D.length ≤ baseFee m := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left 2 y)
    apply darts_bound (p:=p) (r:=r) (u:=u) (v:=v) (j:=j) (((local_nd nd ..).filter _).filter _)
    intro z h
    obtain ⟨d,e⟩ := List.mem_filter.mp h
    obtain ⟨w,b,c,rfl⟩ := (fringe_spec g.tower.table _).mp d
    refine ⟨w,s w.1 ⟨g.all _,?_,?_⟩,rfl⟩
    · intro n
      have q : Foil.red T u w.1 := by rw [a]; exact n
      change flagged T (Foil.form p r u v j w) = true at q
      rw [q] at e; contradiction
    have z := node_iff.mpr b
    have q := fun e => c (node_iff.mp e)
    rcases w with ⟨w,f⟩
    cases f <;> simp [site,twin] at z q <;> simp [Boundary.cut,z,q]
  refine Nat.le_trans (Same.smaller (r:=reserve S T k J ++ D)
    ((local_nd nd T k J).filter _) ?_) (by rw [List.length_append]; exact Nat.add_le_add_left h _)
  intro z h
  apply List.mem_append.mpr
  cases e : flagged T z with
  | false => exact .inr (List.mem_filter.mpr ⟨h,by simp [e]⟩)
  | true => exact .inl (List.mem_filter.mpr ⟨(List.mem_filter.mp h).1,e⟩)

end Base

omit [DecidableEq V] [DecidableEq E] in
theorem marked_charge (q : Foil.Table p r u v j S) (m : Nat)
    (pl : Foil.Planted p L u T m S.length) (nd : C.Nodup)
    (sub : ∀ t ∈ C, t ∈ S ∧ flagged T t = true) :
    m*C.length ≤ 2*S.length := by
  obtain ⟨B,size,e,_⟩ := pl.reserve
  rw [Nat.mul_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right m
    (darts_bound (p:=p) (r:=r) (u:=u) (v:=v) (j:=j) (K:=B) nd ?_)) ?_
  · intro z d
    obtain ⟨t,b⟩ := sub z d
    obtain ⟨x,rfl⟩ := (q.rows _).mp t
    refine ⟨x,?_,rfl⟩
    change Foil.red T u x.1 at b
    rw [e] at b; exact b
  rw [Nat.mul_assoc,Nat.mul_comm _ m]
  exact Nat.mul_le_mul_left _ size

end Reach.Rails
