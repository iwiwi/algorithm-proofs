module

public import Diameter.Initial

@[expose] public section

/-!
# Splitting a rotation system by connected components

The input can be disconnected. Its vertex and face orbits are complete.
We use Euler characteristic only after passing to a connected component.
-/

namespace Diameter.Islands

open Planar.QCircuit Planar.Target

variable {V D F C : Type} {A : Layout V D} {face : D → F}
  {v : V → C} {g : F → C} {i : C} {n h f : Nat}

structure System (A : Layout V D) (face : D → F) : Prop where
  dual : ∀ d, A.rev (A.rev d) = d
  different : ∀ d, A.rev d ≠ d
  stars : Orbits A.rot A.vertex
  regions : Orbits A.next face

structure Labels (A : Layout V D) (face : D → F) (v : V → C) (g : F → C)
    : Prop extends System A face where
  edge : ∀ d, v (A.vertex d) = v (A.End d)
  place : ∀ d, v (A.vertex d) = g (face d)
  linked : ∀ P : V → Prop, (∀ d, P (A.vertex d) → P (A.End d)) →
    ∀ x y, v x = v y → P x → P y

abbrev Fiber (f : V → C) (i : C) := {x : V // i = f x}

def byDart (A : Layout V D) (v : V → C) (d : D) := v (A.vertex d)

abbrev Dart (A : Layout V D) (v : V → C) (i : C) := Fiber (byDart A v) i

theorem along_sub {f : D → D} {Q : D → Prop} {t : {x // Q x} → {x // Q x}}
    (step : ∀ d, (t d).val = f d.val) {d e : {x // Q x}} :
    Along t d e ↔ Along f d.val e.val := by
  refine ⟨Along.lift Subtype.val (fun x => by rw [step]; exact Along.single ..),?_⟩
  intro p
  let P (u : D) := ∃ z, Along t d z ∧ z.val = u
  obtain ⟨z,a,b⟩ := Along.transport P (by
    rintro _ ⟨z,p,rfl⟩
    exact ⟨_,p.more,step z⟩) p ⟨_,.refl,rfl⟩
  rwa [Subtype.ext b] at a

namespace Labels

variable (t : Labels A face v g)
include t

def home (t : Labels A face v g) (i : C) :
    Layout (Fiber v i) (Dart A v i) where
  vertex d := ⟨A.vertex d.val,d.property⟩
  rev d := ⟨A.rev d.val,d.property.trans (t.edge _)⟩
  rot d := ⟨A.rot d.val,by rw [byDart,t.stars.fixed]; exact d.property⟩

def label (t : Labels A face v g) (i : C) (d : Dart A v i) : Fiber g i :=
  ⟨face d.val,d.property.trans (t.place _)⟩

theorem valid (i : C) : (t.home i).Valid (t.label i) := by
  constructor
  · intro d; exact Subtype.ext (t.dual _)
  · intro d e; exact t.different d.val (congrArg Subtype.val e)
  · constructor
    · rintro ⟨x,q⟩
      obtain ⟨d,rfl⟩ := t.stars.full x
      exact ⟨⟨d,q⟩,rfl⟩
    intro x y
    rw [along_sub (f:=A.rot) (fun _ => rfl),←t.stars.iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  · constructor
    · rintro ⟨x,q⟩
      obtain ⟨d,rfl⟩ := t.regions.full x
      exact ⟨⟨d,q.trans (t.place _).symm⟩,rfl⟩
    intro x y
    rw [along_sub (f:=A.next) (fun _ => rfl),←t.regions.iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  intro P step x y hit
  let Q (z) := ∃ a : i = v z, P ⟨z,a⟩
  have next (d) (m : Q (A.vertex d)) : Q (A.End d) := by
    obtain ⟨a,p⟩ := m
    exact ⟨a.trans (t.edge _),step ⟨d,a⟩ p⟩
  obtain ⟨a,p⟩ := t.linked Q next x.val y.val (x.property.symm.trans y.property) ⟨_,hit⟩
  exact p

end Labels

theorem euler_bound (ok : A.Valid face) (x : V) (I : Index V n) (J : Index D h)
    (K : Index F f) : 2*(n+f) ≤ h+4 := by
  obtain ⟨d,_⟩ := ok.stars.full x
  obtain ⟨a,_,_,_⟩ := Layout.bfs ok (Layout.full ok) (fun _ => Iff.rfl) x
  obtain ⟨b,_,sub,_⟩ := Layout.bfs ok.mirror (a.co_span ok J) a.sym_out (face d)
  obtain ⟨xs,xs1,xs2,mx⟩ := a.size I
  obtain ⟨ys,ys1,ys2,my⟩ := b.size K
  have good : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨xs1,ys1,?_⟩
    rintro d md e me rfl
    exact sub _ ((my _).mp me) ((mx _).mp md)
  have lim := le_subset (ys:=J.list) good (fun {_} _ => J.all _)
  rw [List.length_append,J.length] at lim
  omega

end Diameter.Islands
