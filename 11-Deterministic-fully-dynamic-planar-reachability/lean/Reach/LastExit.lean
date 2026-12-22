module
public import Reach.Closure

@[expose] public section

/-! If an exterior ternary vertex can be pulled, its interior
partner is a quotient leaf. There cannot be a second exit on
that side of the comparison region. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

omit [DecidableEq V] in
theorem one_near (h : f ∈ L) (q : g ∈ L) (k : L.length ≤ 1) : f = g := by
  have l := less_one h
  have z : Budget (fun b => b ∈ L ∧ b ≠ f) 0 := l.sub (by omega) (fun _ a => a)
  obtain ⟨s,t,u⟩ := z
  have d := List.length_eq_zero_iff.mp (by omega : s.length = 0)
  apply Classical.byContradiction
  intro ne
  have r := u g ⟨q,Ne.symm ne⟩
  rw [d] at r; contradiction

omit [DecidableEq V] in
theorem leaves.off (l : leaves p K R f x y) (z : R (p f).1 ∧ R (p f).2) : False := by
  rcases l.2.1 with u|u <;> rw [u] at z
  · exact l.2.2.2 z.2
  exact l.2.2.2 z.1

omit [DecidableEq V] in
theorem Region.via (r : Region p K e R) (l : R x) (g : R u)
    (b : bankOf p K e x = bankOf p K e u) : Path (links p (within p K e R)) x u := by
  have q := r.route x l
  rw [b] at q
  exact (reverse q).trans (r.route u g)

namespace Frame
variable (h : Frame p K e R L B k) (r : Region p K e R)
include h r

theorem encompasses (l : leaves p K R f x y) (d : qdeg p L B (rep B x) ≤ 1)
    (g : R u) (b : bankOf p K e x = bankOf p K e u) : B x = B u := by
  have steady : ∀ v w, links p (within p K e R) v w → cell B x v = cell B x w := by
    rintro v w ⟨a,⟨m,n,z⟩,j⟩
    apply Classical.byContradiction
    intro ne
    have cross : cut p (cell B x) a := by
      unfold cut
      rcases j with t|t <;> rw [t]
      · exact ne
      exact Ne.symm ne
    have eq := one_near (h.outPair r l).1
      ((in_exits h.parts).mpr ⟨h.ver.rest a m n,cross⟩) d
    exact l.off (eq.symm ▸ z)
  have t := path_const _ steady (r.via l.2.2.1 g b)
  exact h.parts.co.mp (t.symm.trans (h.parts.inside _))

theorem last_only (l : leaves p K R f x y) (d : qdeg p L B (rep B x) ≤ 1)
    (q : facing p K e R (bankOf p K e x) g) : f = g := by
  obtain ⟨u,v,l',b⟩ := q
  have t := h.encompasses r l d l'.2.2.1 b.symm
  have z := (h.outPair r l').1
  rw [exits,rep,← t] at z
  exact one_near (h.outPair r l).1 z d

theorem degree_cost (l : leaves p K R f x y) (a : selection p L B m) (q : m f) :
    qdeg p L B (rep B x) + qdeg p L B (rep B y) ≤ 4 ∧
    1 ≤ qdeg p L B (rep B x) ∧ 1 ≤ qdeg p L B (rep B y) := by
  refine ⟨?_,List.length_pos_of_mem (h.outPair r l).1,List.length_pos_of_mem (h.outPair r l).2⟩
  have z := (a.good _ q).2
  unfold qends relabel at z
  rcases l.2.1 with u|u <;> rw [u] at z
  · exact z
  rw [Nat.add_comm]; exact z

end Frame
end Reach.Pairs
