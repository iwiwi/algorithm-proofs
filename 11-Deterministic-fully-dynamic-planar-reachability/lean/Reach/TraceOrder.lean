module
public import Reach.TourMap

@[expose] public section

/-! A call with an earlier parent enters only as a top-level request in the relevant subtrace. A sorted request list therefore orders all its distinct children. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

variable {R : Rel Call}

theorem Trace.external (w : Trace A E i L j) (s : Clock A) (u : child A p y)
    (e : pre A p < i) (l : i ≤ pre A y) (b : pre A y < j) : (p,y) ∈ L := by
  rcases (w.find s u.1 l b).2 with m|m
  · rwa [u.2.1] at m
  have h := m.2.1
  rw [u.2.1] at h
  omega

theorem Trace.primary (w : Trace A E (i+1) (next E x) k) (s : Clock A)
    (h : pre A x = i) (u : child A p y) (e : pre A p < i) (l : i < pre A y) :
    k ≤ pre A y := by
  apply Nat.le_of_not_gt
  intro m
  have a := w.external s u (by omega) l m
  have b := (next_iff.mp a).1
  rw [b] at e; omega

theorem Trace.ordered (s : Clock A) (u : child A p y) (v : child A p z)
    (h : pre A y < pre A z) (w : Trace A E i L j)
    (d : L.Pairwise R) (e : pre A p < i) (l : i ≤ pre A y) (m : pre A z < j) :
    R (p,y) (p,z) := by
  induction w with
  | nil => omega
  | skip _ _ _ ih => exact ih (List.pairwise_cons.mp d).2 e l m
  | @take i j k L b x t n a f _ ih =>
    have g : pre A x = i := by rw [pre,n]
    have o : post A x = k := by rw [post,n]
    have q := a.primary s g v e (by omega)
    have := s.no_end v.1 t
    have b₁ := f.external s v (by have := a.mono; omega) (by omega) m
    obtain ⟨d₁,d₂⟩ := List.pairwise_cons.mp d
    by_cases yx : y=x
    · subst y
      have h : b=p := by rw [←u.2.1,par,n]
      subst b
      exact d₁ _ b₁
    have lt : i < pre A y := Nat.lt_of_le_of_ne l (fun a => yx (s.distinct u.1 t (a.symm.trans g.symm)))
    have z := a.primary s g u e lt
    have := s.no_end u.1 t
    exact ih d₂ (by have := a.mono; omega) (by omega) m

theorem Forest.order (w : Forest A E) (u : child A p y) (v : child A p z)
    (h : pre A y < pre A z) (d : (next E p).Pairwise R) : R (p,y) (p,z) := by
  have a := (w.parent_edge u).1
  have b := (w.parent_edge v).1
  exact (w.scan a.first).ordered w.toClock u v h d (Nat.lt_succ_self _) (w.before a u.2.2) b.lt

theorem root_visited {V : List Nat} {A : State} (m : visit E V = A)
    (h : Root A x) : x ∈ V := by
  subst A
  have q := (complete E (roots V)).1
  have u := clock E (roots V)
  have p := h.1
  have w := Nat.lt_trans (u.bounds p).2.1 (u.bounds p).2.2
  rcases (q.find u p (Nat.zero_le _) w).2 with z|z
  · obtain ⟨v,k,d⟩ := List.mem_map.mp z
    exact (show v = x from congrArg Prod.snd d) ▸ k
  have := z.2.2.1
  exact False.elim (Nat.ne_of_lt this (congrArg (pre (visit E V)) h.2))

end Reach.DF
