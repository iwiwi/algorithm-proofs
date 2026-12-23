module

public import Diameter.FanCycle

@[expose] public section

namespace Diameter.Fan

open Planar.QCircuit Planar.Target

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m b n h f : Nat} {t : Strip D B m}

theorem triple {X : Type} {g : X → X} {x y z : X}
    (a : g x = y) (u : g y = z) (c : g z = x)
    {d e : X} (p : d = x ∨ d = y ∨ d = z) (q : e = x ∨ e = y ∨ e = z) :
    Along g d e := by
  have h : Along g x y := a ▸ Along.single g x
  have i : Along g y z := u ▸ Along.single g y
  have j : Along g z x := c ▸ Along.single g z
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;>
    first | exact .refl | exact h | exact i | exact j | exact h.trans i |
      exact i.trans j | exact j.trans h

namespace Proper

variable (p : Proper t A face out) (ok : A.Valid face)

include p ok

theorem old_walk {x y} (ne : face x ≠ out) (a : Along A.next x y) :
    Along (t.advance A) (.old x) (.old y) := by
  induction a with
  | refl => exact .refl
  | @more y l ih =>
    have b := (p.internal y).mpr (fun h => ne (((ok.regions.iff ..).mpr l).trans h))
    have u := ih.more
    rwa [Strip.advance,b] at u

theorem together {s : Tile F B m} {d e : Arc D B m}
    (i : t.label face out d = s) (j : t.label face out e = s) : Along (t.advance A) d e := by
  rcases s with z|x|r
  · by_cases h : z = out
    · subst z
      obtain ⟨a,rfl⟩ := (p.rim_iff _).mp i
      obtain ⟨b,rfl⟩ := (p.rim_iff _).mp j
      exact around _ _ _ _
    obtain ⟨x,a,rfl⟩ := (p.old_iff _ h).mp i
    obtain ⟨y,b,rfl⟩ := (p.old_iff _ h).mp j
    exact p.old_walk ok (by rwa [a]) ((ok.regions.iff ..).mp (a.trans b.symm))
  · exact triple (x:=.old (t.edge x)) (y:=.mid x) (z:=.up x)
      (by simp [Strip.advance,p.finds]) rfl rfl ((p.side_iff _ _).mp i)
      ((p.side_iff _ _).mp j)
  exact triple (x:=.cross r) (y:=.down r) (z:=.forward r) rfl rfl rfl ((last_iff ..).mp i) ((last_iff ..).mp j)

theorem orbits : Orbits (t.map A).next (t.label face out) := by
  rw [p.next_eq ok]
  constructor
  · rintro (z|x|r)
    · by_cases h : z = out
      · subst z; exact ⟨.rim ⟨0,p.pos⟩,rfl⟩
      obtain ⟨d,u⟩ := ok.regions.full z
      exact ⟨.old d,(p.old_iff _ h).mpr ⟨d,u,rfl⟩⟩
    · exact ⟨.mid x,rfl⟩
    exact ⟨.cross r,rfl⟩
  intro x y
  exact ⟨fun e => p.together ok e rfl,Along.invariant (p.keep ok)⟩

theorem dual : ((t.map A).mirror (t.label face out)).Linked := by
  intro P edge
  let L := t.label face out
  have swap (i : Arc D B m) : P (L i) = P (L (t.rev A i)) := by
    refine propext ⟨edge i,?_⟩
    have h : P (L (t.rev A i)) → P (L (t.rev A (t.rev A i))) := edge (t.rev A i)
    rwa [p.reverse ok] at h
  have last (i : Fin m) : P (.inr (.inr i)) = P (.inl out) := swap (.forward i)
  have sides (x : B) : P (.inr (.inl x)) = P (.inl out) := by
    let Q (x : B) := P (.inr (.inl x))
    have q (x) : Q (t.move x) = Q x := by
      have b := swap (.mid x)
      cases e : t.turn x with
      | none => simpa only [L,Strip.rev,e,Strip.label] using b.symm
      | some i =>
        have a : Q x = P (.inr (.inr i)) := by
          simpa only [L,Strip.rev,e,Strip.label] using b
        have c : P (.inr (.inr i)) = Q (t.move (t.last i)) := swap (.down i)
        rw [(p.boundary _ _ e).1] at c
        exact c.symm.trans a.symm
    let H d := ∃ z, d = t.edge z ∧ Q z = Q x
    have step (d) (h : H d) : H (A.next d) := by
      obtain ⟨z,rfl,u⟩ := h
      exact ⟨_,p.next _,(q _).trans u⟩
    let i : Fin m := ⟨0,p.pos⟩
    obtain ⟨z,v,u⟩ := Along.transport H step ((ok.regions.iff ..).mp
      ((p.border x).trans (p.border (t.last i)).symm)) ⟨x,rfl,rfl⟩
    have e : t.last i = z := Option.some.inj ((p.finds _).symm.trans ((p.key ..).mpr v.symm))
    have a : Q (t.last i) = P (.inr (.inr i)) := (swap (.cross i)).symm
    rw [e] at a
    exact u.symm.trans (a.trans (last i))
  have old (d) : P (L (.old d)) = P (.inl (face d)) := by
    unfold L
    cases e : t.hit d with
    | none => simp [Strip.label,e]
    | some x =>
      rw [show face d = out from (p.rim d).mpr ⟨_,e⟩]
      simpa [Strip.label,e] using sides x
  have apply_old (d) : P (.inl (face d)) → P (.inl (face (A.rev d))) :=
    Eq.mp ((old d).symm.trans ((swap (.old d)).trans (old (A.rev d))))
  have equal (s) : P s = P (.inl out) := by
    rcases s with z|x|i
    · exact propext ⟨ok.mirror.link (fun x => P (.inl x)) apply_old z out,
        ok.mirror.link (fun x => P (.inl x)) apply_old out z⟩
    · exact sides x
    exact last i
  exact fun s t => Eq.mp ((equal s).trans (equal t).symm)

omit ok in
def sphere (p : Proper t A face out) (S : A.Sphere face n h f) (I : Index B b) :
    (t.map A).Sphere (t.label face out) (n+m) (h+(b+b+(m+m+(m+m)))) (f+(b+m)) :=
  let X := S.vertices.sum (Index.fin m)
  let Y := index S.darts I m
  let Z := S.faces.sum (I.sum (Index.fin m))
  have e : 2*(n+m+(f+(b+m))) = h+(b+b+(m+m+(m+m)))+4 := by have := S.euler;omega
  ⟨StitchMap.valid (A:=t.map A) (face:=t.label face out) X Y Z
    (p.reverse S.toValid) (distinct S.toValid) (p.orbits S.toValid)
    (p.fixed S.toValid) (full S.toValid) (p.dual S.toValid) e (.rim ⟨0,p.pos⟩),
    X,Y,Z,e⟩

end Proper
end Diameter.Fan
