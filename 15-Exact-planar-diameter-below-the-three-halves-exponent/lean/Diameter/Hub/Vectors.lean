module

public import Diameter.Hub.Cut

@[expose] public section

/-!
# Obtaining the two vectors of hub distances

One feasible potential suffices for both directions.
-/

namespace Diameter.Hub

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W M : Nat}
    {G : Graph X} {w : Y → Int} {p : X → Int}
    (S : A.Sphere face n h f) (z : enough n) (sparse : h ≤ 6*n)

def mirror (A : Layout X Y) (w : Y → Int) (d : Y) := w (A.rev d)

theorem mirror_eq (v : A.Valid face) (w : Y → Int) :
    network A (mirror A w) = rev (network A w) := by
  funext x y c;apply propext
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨A.rev d,by rw [Layout.End,v.dual],rfl,rfl⟩
  rintro ⟨d,rfl,rfl,rfl⟩
  exact ⟨A.rev d,by rw [Layout.End,v.dual],rfl,by rw [mirror,v.dual]⟩

theorem reversed (v : A.Valid face) (e : Reduction A w G (universal n) n)
    (q : Feasible (network A w) p) :
    Feasible (network A (mirror A w)) (fun x => -p x) ∧
    Simulates (rev G) (network A (mirror A w)) id ∧
    (∀ x y c, rev G x y c → network A (mirror A w) x y c) ∧ Reaches (rev G) := by
  rw [mirror_eq v]
  refine ⟨?_,?_,fun x y c f => e.sub y x c f,?_⟩
  · intro x y c f
    have := q y x c f
    dsimp only
    omega
  · intro x y c f
    obtain ⟨_,l,t⟩ := e.real _ _ _ f
    exact ⟨_,l.rev,t⟩
  intro x y
  obtain ⟨_,l⟩ := e.full y x
  exact ⟨_,l.rev⟩

def toward (o : X) (w : Y → Int) (p : X → Int) :=
  origin A S.vertices S.darts o w p (width n)

def vectors (o : X) (w : Y → Int) (p : X → Int) : Meter ((X → Int) × (X → Int)) :=
  let a := toward S o w p
  let b := toward S o (mirror A w) (fun x => -p x)
  ⟨(a.out,b.out),a.work+b.work+8⟩

include z sparse in
theorem toward_spec (o : X) (g : Feasible (network A w) p)
    (sim : Simulates G (network A w) id)
    (sub : ∀ x y c, G x y c → network A w x y c) (full : Reaches G) :
    let v := toward S o w p
    (∀ x, Shortest G x o (v.out x)) ∧ Power (base n) v.work (E+500) := by
  have env := rounded (W:=0) z (by rw [Nat.zero_pow (by decide : 0 < exponent)];exact Nat.zero_le _) sparse
  have cap : n+h < 2^(width n) := by
    apply env.space.fits (i:=2*E) _ (by decide)
    have := env.upper
    have := env.darts
    power_setup env.space.toBase
    closed_cost
  have r := origin_spec S.vertices S.darts o p g sim sub full cap
  refine ⟨r.1,?_⟩
  have := env.upper
  have := env.darts
  power_setup env.space.toBase
  apply Power.down _ r.2
  unfold Seeded.cost Seeded.fee
  closed_cost

include z sparse in
theorem vectors_spec (o : X) (e : Reduction A w G (universal n) n)
    (q : Feasible (network A w) p) :
    let v := vectors S o w p
    (∀ x, Shortest G x o (v.out.1 x)) ∧ (∀ y, Shortest G o y (v.out.2 y)) ∧
      Power (base n) v.work (E+510) := by
  obtain ⟨q',a,b,c⟩ := reversed S.toValid e q
  have i := toward_spec S z sparse o q e.real e.sub e.full
  have j := toward_spec S z sparse o q' a b c
  refine ⟨i.1,fun y => (j.1 y).rev,?_⟩
  have := i.2
  have := j.2
  have d := (capacious z).toBase
  power_setup d
  rw [vectors]
  dsimp only
  closed_cost

end Diameter.Hub
