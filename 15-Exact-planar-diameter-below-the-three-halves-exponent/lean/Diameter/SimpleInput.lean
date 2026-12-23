module

public import Diameter.OriginalDiameter

@[expose] public section

/-!
# Linear incidence bound from the input conditions

The only possible digon in a connected simple map is the
two-sided face of the single-edge graph.
-/

namespace Diameter.Incidence

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f : Nat} (S : A.Sphere face n h f) (ok : A.Simple)

include S

theorem fixed_star (d : D) (q : A.rot d = d) :
    ∀ x, A.vertex x = A.vertex d → x = d := by
  intro x h
  have p := (S.stars.iff d x).mp h.symm
  exact p.transport (· = d) (by rintro _ rfl; exact q) rfl

theorem head_next (d : D) : A.vertex (A.next d) = A.vertex (A.rev d) :=
  S.stars.fixed _

include ok

theorem digon (d : D) (q : A.next (A.next d) = d) : h ≤ 6*n := by
  have e : A.next d = A.rev d := ok.2 _ _ (head_next S _) (by
    rw [← head_next S,q,S.dual])
  have a : A.rot d = d := by rwa [e,Layout.next,S.dual] at q
  have b : A.rot (A.rev d) = A.rev d := e
  let P x := x = A.vertex d ∨ x = A.vertex (A.rev d)
  have step (x) (p : P (A.vertex x)) : P (A.vertex (A.rev x)) := by
    rcases p with s|s
    · rw [fixed_star S d a x s]
      exact .inr rfl
    rw [fixed_star S _ b x s,S.dual]
    exact .inl rfl
  have all (x) : P x := S.link P step _ x (.inl rfl)
  have c := S.darts.cover (P:=fun _ => True) (ys:=[d,A.rev d]) (by
    intro x _
    rcases all (A.vertex x) with m|m
    · simp [fixed_star S _ a x m]
    simp [fixed_star S _ b x m])
  rw [S.darts.everything] at c
  have := (S.vertices.key (A.vertex d)).isLt
  change h ≤ 2 at c
  omega

def first (A : Layout V D) (d : D) (i : Fin 3) :=
  if i = 0 then d else if i = 1 then A.next d else A.next (A.next d)

omit ok in
theorem preserves (d : D) (i : Fin 3) : face (first A d i) = face d := by
  unfold first
  split
  · rfl
  split <;> simp only [S.regions.fixed]

theorem distinct (d : D) (p : A.next (A.next d) ≠ d) (i j : Fin 3)
    (h : first A d i = first A d j) : i = j := by
  have ne (x : D) : A.next x ≠ x := fun s => ok.1 x
    ((congrArg A.vertex s).symm.trans (head_next S _))
  unfold first at h
  have a := ne d
  have b := ne (A.next d)
  repeat' split at h
  all_goals first | omega | exact False.elim (a h) | exact False.elim (b h) |
    exact False.elim (p h) | exact False.elim (a h.symm) | exact False.elim (b h.symm) |
    exact False.elim (p h.symm)

theorem linear : h ≤ 6*n := by
  by_cases p : ∃ d, A.next (A.next d) = d
  · obtain ⟨d,s⟩ := p
    exact digon S ok d s
  let r (x) := (S.regions.full x).choose
  let g (x : F × Fin 3) := first A (r x.1) x.2
  have tag (x : F × Fin 3) : face (g x) = x.1 :=
    (preserves S ..).trans (S.regions.full x.1).choose_spec
  have t := (S.faces.times (Index.fin 3)).image_bound S.darts (P:=fun _ => True)
    (Q:=fun _ => True) g (fun _ _ => trivial) (by
      rintro ⟨x,i⟩ ⟨y,j⟩ e
      have v : x = y := (tag _).symm.trans ((congrArg face e).trans (tag _))
      subst y
      exact Prod.ext rfl (distinct S ok _ (fun q => p ⟨_,q⟩) _ _ e))
  rw [Index.everything,Index.everything] at t
  have := S.euler
  omega

end Diameter.Incidence
