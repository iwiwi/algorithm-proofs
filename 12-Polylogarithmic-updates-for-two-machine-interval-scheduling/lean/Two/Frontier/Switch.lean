module
public import Two.Frontier.FreshTag

@[expose] public section

namespace Two
open Keys
namespace Duo

variable {P : Int} {a A : Duo} {l : Book} {s t : Keys}

def Book.all (l : Book) := (l.base.union l.mid).union l.endpts

def fallback (P : Int) (a A : Duo) (l : Book) (x : Int) :=
  if a.f x < A.f x ∧ ¬Supports P l.mid (A.f x) then A.f x else A.d x

theorem Covers.restore (hp : 0 < P) (q : Covers P a A l) (m : a.Ok P) (u : A.Ok P)
    (n : Inside P l.all) : overlay P (fallback P a A l) l.all (adj P a.d) = a.d := by
  apply overlay_eq hp m.high n
  · intro x
    rw [fallback]
    split
    next h => exact Int.le_of_not_gt fun e => h.2 (q.inner x h.1 e)
    exact q.hi x
  · intro x h
    simp only [repeats,Book.all,mem_union]
    apply Classical.byContradiction
    intro e
    exact h (q.query u x (fun b => e (.inr b)) (fun b => e (.inl (.inl b)))
      (fun b => e (.inl (.inr b))))

def Book.moving (l : Book) (P : Int) (a : Duo) :=
  l.all.union (transmit P (nextOut P a.f) l.base)

def Book.exposed (l : Book) (P : Int) (a A : Duo) (s t : Keys) :=
  (l.moving P a).union (gain P s t a.f A.f)

theorem Covers.fast (q : Covers P a A l) : Release P l.base a.f A.f :=
  ⟨q.lo, fun x e => q.shift x (by have := q.lo x; omega)⟩

theorem next_circle (hp : 0 < P) (c : a.Ok P) :
    Circle P (nextOut P a.f) := by
  have plus : Circle P (fun x => x+1) :=
    ⟨fun h => by omega,fun x d _ => by omega⟩
  exact ((c.base.adjoint hp).cat plus).cat c.base

theorem Covers.exposed (hp : 0 < P) (q : Covers P a A l) (m : a.Ok P) (u : A.Ok P)
    (n : Inside P s) (inc : ∀ x ∈ s, x ∈ t) :
    Alters P s (l.exposed P a A s t) a.d A.d := by
  intro x sx neq
  have h := q.exception m x (by have := q.hi x; omega)
  simp only [repeats,Book.exposed,Book.moving,Book.all,mem_union]
  rcases h with e|e|⟨lt,e⟩
  · exact .inl (.inl (.inr e))
  · exact .inl (.inl (.inl (.inl e)))
  by_cases y : repeats P (transmit P a.f s) (A.f x)
  · rw [transmit_eq n m.base] at y
    obtain ⟨z,_,v⟩ := y
    have w := q.adjacent hp m lt (Int.le_of_eq e.symm) v
    rw [e,w.1]
    exact .inl (.inr (trans_hit (next_circle hp m) w.2))
  rw [e]
  exact .inr ((mem_diff ..).mpr ⟨trans_hit u.base (inc _ sx),y⟩)

def Book.pivots (l : Book) (P : Int) (a A : Duo) :=
  ((transmit P (adj P a.d) l.all).union (transmit P (adj P a.f) l.base)).union
    (transmit P (fun x => adj P A.f (x-1)) l.mid)

def Book.back (l : Book) (P : Int) (a A : Duo) (s t : Keys) :=
  (l.pivots P a A).union (gain P s t (adj P a.f) (adj P A.f))

theorem adj_fixed {f : Int → Int} (hp : 0 < P) (c : Circle P f) (x : Int) :
    adj P f (f (adj P f x)) = adj P f x :=
  Int.le_antisymm ((c.adjoint hp).mono (adj_at hp c _))
    ((adj_le hp c ..).mpr (Int.le_refl _))

theorem Covers.back (hp : 0 < P) (q : Covers P a A l) (m : a.Ok P) (u : A.Ok P)
    (n : Inside P s) (inc : ∀ x ∈ s, x ∈ t) :
    Alters P s (l.back P a A s t) (adj P a.d) (adj P A.d) := by
  intro y sy neq
  let z := adj P a.d y
  have b : a.d z ≤ y := adj_at hp m.high y
  have c : y < A.d z := by
    apply Int.lt_of_not_ge
    intro h
    exact neq (Int.le_antisymm ((adj_le hp u.high ..).mpr h)
      ((adj_le hp m.high ..).mpr (Int.le_trans (q.hi _) (adj_at hp u.high _))))
  have fixed : adj P a.d (a.d z) = z := adj_fixed hp m.high _
  have early (k : repeats P l.all (a.d z)) :
      repeats P (transmit P (adj P a.d) l.all) z := by
    have g := trans_hit (m.high.adjoint hp) k
    rwa [fixed] at g
  simp only [repeats,Book.back,Book.pivots,mem_union]
  rcases q.exception m z (by omega) with e|e|⟨lt,eq⟩
  · exact .inl (.inl (.inl (early ((mem_union ..).mpr (.inr e)))))
  · exact .inl (.inl (.inl (early ((mem_union ..).mpr
      (.inl ((mem_union ..).mpr (.inl e)))))))
  have k (h : a.f z < a.f (z+1)) :
      repeats P (transmit P (adj P a.f) l.base) z := by
    have p := trans_hit (m.base.adjoint hp) (q.shift z lt)
    have v := adj_le hp m.base (z+1) (a.f z)
    have w := (adj_le hp m.base z (a.f z)).mpr (Int.le_refl _)
    rwa [show adj P a.f (a.f z) = z by omega] at p
  by_cases r : a.f z < a.f (z+1)
  · exact .inl (.inl (.inr (k r)))
  by_cases j : A.f (z+1) ≤ y
  · have e : y < a.d (z+1) := adj_next hp m.high y
    have f := u.base.mono (show z ≤ z+1 by omega)
    have g := q.inner (z+1) (by omega) (by omega)
    by_cases h : A.f z = A.f (z+1)
    · rw [← h,← eq] at g
      exact .inl (.inl (.inl (early ((mem_union ..).mpr
        (.inl ((mem_union ..).mpr (.inr g)))))))
    have w : Circle P (fun x => x-1) :=
      ⟨fun e => by omega,fun x d _ => by omega⟩
    have t' := trans_hit (w.cat (u.base.adjoint hp)) g
    have z₁ := adj_le hp u.base z (A.f (z+1)-1)
    have z₂ := adj_le hp u.base (z+1) (A.f (z+1)-1)
    rw [show adj P A.f (A.f (z+1)-1) = z by omega] at t'
    exact .inl (.inr t')
  have z₁ := adj_le hp u.base z y
  have z₂ := adj_le hp u.base (z+1) y
  have fix : adj P A.f y = z := by omega
  right
  apply (mem_diff ..).mpr
  refine ⟨?_,?_⟩
  · have step := trans_hit (u.base.adjoint hp) (inc _ sy)
    rwa [fix] at step
  intro h
  change repeats P (transmit P (adj P a.f) s) z at h
  rw [transmit_eq n (m.base.adjoint hp)] at h
  obtain ⟨w,_,e⟩ := h
  have p := adj_at hp m.base w
  have v := adj_next hp m.base w
  rw [e] at p v
  omega

end Duo
end Two
