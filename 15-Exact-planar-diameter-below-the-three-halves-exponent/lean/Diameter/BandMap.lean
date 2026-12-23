module

public import Diameter.Bands

@[expose] public section

namespace Diameter.Padding.Bands.Sound

open Planar.QCircuit Sides Sides.Side

variable {V D R F Z : Type} {A : Layout V D} {face : D → Z}
  {b : Bands D R F} {n h f s : Nat}
  (a : Sound b A)

include a

theorem different (S : A.Valid face) (ok : A.Loopless) (d) :
    head A b d ≠ head A b (advance d) := by
  rcases d with ⟨x|y,i⟩
  · cases i with
    | one =>
      cases x with
      | inl d =>
        simp only [head,advance,succ,a.old,base,Layout.next_vertex S,Ne,Sum.inl.injEq]
        exact ok d
      | inr r =>
        simp only [head,advance,succ,a.ring,base,Ne,Sum.inr.injEq,Sum.inl.injEq]
        exact Ne.symm (a.ne r)
    | two => exact a.distinct_slant _
    | three => exact Ne.symm (a.distinct_up _)
  have t := (a.boundary _ _ (a.last y)).2
  cases i with
  | one =>
    have h := a.distinct_slant (b.tail y)
    rw [t.1] at h
    exact Ne.symm h
  | two =>
    have h := a.distinct_up (b.move (b.tail y))
    rw [t.2] at h
    exact h
  | three => exact fun e => a.ne y (Sum.inl.inj (Sum.inr.inj e))

theorem all (S : A.Valid face) (v : Node V R F) : ∃ d, head A b d = v := by
  rcases v with x|r|z
  · obtain ⟨d,rfl⟩ := S.stars.full x
    exact ⟨(.inl (.inl d),one),rfl⟩
  · exact ⟨(.inl (.inr r),one),rfl⟩
  obtain ⟨s,e⟩ := a.hub z
  exact ⟨(.inl s,three),congrArg Sum.inr e⟩

theorem trace (S : A.Valid face) (P : Tile D R → Prop)
    (step : ∀ i, P i.1 → P (pair A b i).1) (x y : Tile D R) : P x → P y := by
  have swap (i : Dart D R) : P i.1 = P (pair A b i).1 := by
    refine propext ⟨step i,?_⟩
    simpa only [a.reverse S] using step (pair A b i)
  let U (i : Station D R) := P (.inl i)
  have side (r : R) : P (.inr r) = U (b.tail r) := swap (.inr r,one)
  have next (i : Station D R) : U (b.move i) = U i := by
    have h := swap (.inl i,two)
    cases e : b.turn i with
    | none => simpa only [pair,middle,e] using h.symm
    | some r =>
      have t : P (.inr r) = U (b.move (b.tail r)) := swap (.inr r,two)
      rw [(a.boundary _ _ e).1] at t
      exact t.symm.trans (by simpa only [pair,middle,e] using h.symm)
  let Q (d : D) := U (.inl d)
  have old (i j) (h : face i = face j) : Q i = Q j :=
    Planar.Target.Along.invariant (u:=Q) (fun d => by
      have e := next (.inl d)
      rw [a.old] at e
      exact e) ((S.regions.iff ..).mp h)
  let C (z : Z) := ∃ i, face i = z ∧ Q i
  have spread (d : D) : C (face d) → C (face (A.rev d)) := by
    rintro ⟨i,p,q⟩
    have v : Q d = Q (A.rev d) := swap (.inl (.inl d),one)
    exact ⟨_,rfl,Eq.mp ((old _ _ p).trans v) q⟩
  have constant (d e) (h : Q d) : Q e := by
    obtain ⟨i,w,t⟩ := S.mirror.link C spread (face d) (face e) ⟨d,rfl,h⟩
    exact Eq.mp (old _ _ w) t
  have base (s : Station D R) : ∃ d, U s = Q d := by
    induction s using WellFounded.induction (measure b.level).wf with
    | h i ih =>
      cases i with
      | inl d => exact ⟨d,rfl⟩
      | inr y =>
        obtain ⟨d,q⟩ := ih _ (a.lower y)
        have eq : P (.inr y) = U (.inr y) := swap (.inr y,three)
        exact ⟨d,eq.symm.trans ((side y).trans q)⟩
  have known (z) : ∃ d, P z = Q d := by
    cases z with
    | inl s => exact base s
    | inr r => rw [side]; exact base _
  obtain ⟨i,h⟩ := known x
  obtain ⟨j,q⟩ := known y
  rw [h,q]
  exact constant _ _

def join (S : A.Valid face) (ok : A.Loopless) : Join (Node V R F) (Tile D R) :=
  ⟨head A b,pair A b,a.reverse S,a.endpoints S,a.different S ok,a.all S,a.trace S⟩

def sphere (a : Sound b A) (S : A.Sphere face n h f) (ok : A.Loopless)
    (d : D) (I : Index R s) (J : Index F f) :
    (a.join S.toValid ok).map.Sphere Prod.fst (n+(s+f)) ((h+s+s)*3) (h+s+s) :=
  (a.join S.toValid ok).sphere (S.vertices.sum (I.sum J)) ((S.darts.sum I).sum I)
    (by have := S.euler; omega) (.inl (.inl d))

end Diameter.Padding.Bands.Sound
