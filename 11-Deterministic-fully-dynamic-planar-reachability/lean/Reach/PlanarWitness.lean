module
public import Reach.PlanarBound

@[expose] public section

/-! Select the edge witnesses for a minor with one ordered representative for every undirected edge. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}
variable {n : Nat} {J : List (Fin n × Fin n)} {G : Rel (Fin n)}
  {f : V → Fin n} {M : Fin n → PredV V} {z : Fin n × Fin n → E}
  {s t : Fin n × Fin n}

structure Pattern (G : Rel (Fin n)) (J : List (Fin n × Fin n)) (r : Nat) : Prop where
  arc : ∀ v ∈ J, G v.1 v.2
  ordered : ∀ v ∈ J, v.1.val < v.2.val
  once : J.Nodup
  mark : r = 3 ∨ r = 4 ∧ ∃ c : Signal (Fin n), ∀ v ∈ J, (c v.1 ^^ c v.2) = true

structure Selected (p : Ends V E) (L : List E) (J : List (Fin n × Fin n))
    (f : V → Fin n) (M : Fin n → PredV V) (z : Fin n × Fin n → E) : Prop where
  sets : ∀ i, Wagner.connected (whole p L) (M i)
  inside : ∀ i x, M i x → f x = i
  choice : ∀ t ∈ J, z t ∈ L ∧ ∃ x y, M t.1 x ∧ M t.2 y ∧ joins p (z t) x y

theorem Pattern.select (h : Pattern G J r) (i : Fin n) (e : E)
    (m : Wagner.minor G (whole p L)) : ∃ f M z, Selected p L J f M z := by
  classical
  obtain ⟨B,c,u,d⟩ := m
  let f (x : V) := if w : ∃ j, B j x then Classical.choose w else i
  have a (j) (x) (v : B j x) : f x = j := by
    have k : ∃ i, B i x := ⟨_,v⟩
    exact (dite_eq_left k).trans (u _ _ x (Classical.choose_spec k) v)
  have w : ∀ t : Fin n × Fin n, ∃ z, t ∈ J →
      z ∈ L ∧ ∃ x y, B t.1 x ∧ B t.2 y ∧ joins p z x y := by
    intro t
    by_cases v : t ∈ J
    · obtain ⟨x,y,s,t,z,l,k⟩ := d _ _ (h.arc _ v)
      exact ⟨z,fun _ => ⟨l,x,y,s,t,k⟩⟩
    exact ⟨e,fun r => False.elim (v r)⟩
  obtain ⟨z,q⟩ := Classical.axiomOfChoice w
  exact ⟨f,B,z,c,a,q⟩

namespace Selected
variable (w : Selected p L J f M z)
include w

theorem ends (m : t ∈ J) : joins (relabel p f) (z t) t.1 t.2 := by
  obtain ⟨_,x,y,h,k,v⟩ := w.choice t m
  simpa only [w.inside _ _ h,w.inside _ _ k] using joins_map v f

theorem member (m : t ∈ J) :
    M (f (p (z t)).1) (p (z t)).1 ∧ M (f (p (z t)).2) (p (z t)).2 := by
  obtain ⟨_,x,y,h,k,v⟩ := w.choice t m
  rcases v with l|l <;> simp [l,w.inside _ _ h,w.inside _ _ k,h,k]

variable (h : Pattern G J r)
include h

theorem match_ends (a : t ∈ J) (b : s ∈ J)
    (u : joins (relabel p f) (z s) ((relabel p f) (z t)).1 ((relabel p f) (z t)).2) :
    s = t := by
  have k := h.ordered _ a
  have l := h.ordered _ b
  rcases w.ends a with x|x <;> rcases w.ends b with y|y <;>
    simp only [joins,x,y,Prod.mk.injEq] at u <;>
    rcases u with ⟨j,m⟩|⟨j,m⟩ <;> first | exact Prod.ext j m | exact Prod.ext m j | omega

end Selected

end Reach.Planarity
