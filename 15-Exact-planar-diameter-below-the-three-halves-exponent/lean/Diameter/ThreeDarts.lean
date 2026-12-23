module

public import Diameter.FanSphere
public import Diameter.FanIndex

@[expose] public section

/-!
# Recovering one triple per bounded face
-/

namespace Diameter

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F} {out : F}
  {h f n k : Nat}

structure Triangulated (A : Layout V D) (face : D → F) (out : F) : Prop where
  step : ∀ d, face d ≠ out → A.next (A.next (A.next d)) = d
  moving : ∀ d, face d ≠ out → A.next d ≠ d

namespace Triangulated

variable (t : Triangulated A face out) (ok : A.Valid face)

def triangle (t : Triangulated A face out) (ok : A.Valid face)
    (v : F) (ne : v ≠ out) (d : D) (atD : face d = v) : Triangle A face v :=
  have h : face d ≠ out := atD ▸ ne
  have e := t.step d h
  have a := t.moving d h
  have p := ok.regions.fixed d
  have q := ok.regions.fixed (A.next d)
  ⟨d,A.next d,A.next (A.next d),Ne.symm a,fun g => a ((congrArg A.next g).trans e),
    Ne.symm (t.moving _ (by rwa [p])),atD,p.trans atD,q.trans (p.trans atD),
    (Layout.next_vertex ok _).symm,(Layout.next_vertex ok _).symm,by
      rw [←Layout.next_vertex ok,e],by
      intro x g
      have r := (ok.regions.iff ..).mp (atD.trans g.symm)
      clear g
      induction r with
      | refl => exact .inl rfl
      | @more x r ih =>
        rcases ih with rfl|rfl|rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        exact .inl e⟩

structure Bounded (A : Layout V D) (face : D → F) (out : F) where
  triangle : ∀ v, v ≠ out → Triangle A face v
  faces : Trees.Faces D F
  distinct : faces.names.Nodup
  all : ∀ y, y ∈ faces.names ↔ y ≠ out
  triple : ∀ y, ∀ h : y ≠ out, let q := triangle y h
    faces.triple y = (q.x,q.y,q.z)

variable [DecidableEq F] [Inhabited D]

def collect (S : A.Sphere face n h f) (t : Triangulated A face out) (cap : f ≤ 2^k) :
    Meter (Bounded A face out) :=
  let q := Separator.sample S.darts S.faces face
  let names := S.faces.list.filter (fun y => decide (y ≠ out))
  let a : Trees.Faces D F :=
    ⟨names,fun v => let d := q.out v; (d,A.next d,A.next (A.next d))⟩
  have hit := (Separator.sample_spec S cap).1
  ⟨⟨fun v ne => t.triangle S.toValid v ne (q.out v) (hit v),a,S.faces.unique.filter _,
    fun y => by simp [a,names,S.faces.all],fun _ _ => rfl⟩,q.work+4*f+5⟩

theorem bill (S : A.Sphere face n h f) (t : Triangulated A face out) (cap : f ≤ 2^k) :
    (collect S t cap).work ≤ Separator.sampleFee h f k+4*f+5 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Separator.sample_spec S cap).2 _) _

end Triangulated

namespace Fan.Proper

variable {m : Nat} {B : Type} {t : Strip D B m} (p : Proper t A face out)
  (ok : A.Valid face) (z : Triangulated A face out)

include p ok z

theorem inner : Triangulated (t.map A) (t.label face out) (.inl out) := by
  have triple (d : D) (e : t.hit d = none) :
      t.advance A (t.advance A (t.advance A (.old d))) = .old d := by
    have b := (p.internal d).mp e
    have x := (p.internal (A.next d)).mpr (by rwa [ok.regions.fixed])
    have y := (p.internal (A.next (A.next d))).mpr (by rwa [ok.regions.fixed,ok.regions.fixed])
    simp [Strip.advance,e,x,y,z.step d b]
  constructor
  · rw [p.next_eq ok]
    intro d ne
    cases d with
    | old d =>
      cases e : t.hit d with
      | none => exact triple d e
      | some x =>
        obtain rfl := (p.key ..).mp e
        simp [Strip.advance,p.finds]
    | rim => exact (ne rfl).elim
    | mid x => simp [Strip.advance,p.finds]
    | up x => simp [Strip.advance,p.finds]
    | _ => rfl
  rw [p.next_eq ok]
  intro d ne
  cases d with
  | old d =>
    cases e : t.hit d with
    | none => simpa [Strip.advance,e] using z.moving d ((p.internal d).mp e)
    | some x => simp [Strip.advance,e]
  | rim => exact (ne rfl).elim
  | _ => simp [Strip.advance]

end Fan.Proper

namespace Opening

open Islands

variable {X Y : Type} {G : Layout X Y} {u : Patch G} {φ : Y → F}
    {r : Gallery u φ n} {p : u.p.F}

def outer (r : Gallery u φ n) (p : u.p.F) : Fiber r.parts.g (tag r.parts.g p) :=
  ⟨.inr p,rfl⟩

theorem triangulated (S : G.Sphere φ n h f) (tri : G.Tri) (ok : G.Loopless) :
    Triangulated (r.map p) (r.label p) (outer r p) := by
  constructor
  · intro d e
    exact triangular tri S r.ext r.parts.ok (Index.fin _) p d (fun q => e (Subtype.ext q))
  intro d _ e
  have a := congrArg (r.map p).vertex e
  rw [Layout.next_vertex (r.parts.ok.valid _)] at a
  have z := congrArg (fun x => project u x.val) a
  change project u (r.a.model.End d.val) = project u (r.a.model.vertex d.val) at z
  rw [sameTail _ S.toValid,sameHead] at z
  exact ok _ z.symm

end Opening
end Diameter
