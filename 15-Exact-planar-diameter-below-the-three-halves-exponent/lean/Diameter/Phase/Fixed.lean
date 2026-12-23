module

public import Diameter.Phase.Batch

@[expose] public section

/-!
# Reading both metrics from the true dart-endpoint distances
-/

namespace Diameter.Phase

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W : Nat}
    {P b : Int} {δ K L : X → X → Int} {p : X → Int} {q : Y → Nat}
    {G : Graph X} {w : Y → Int} {o : X}

def transform (f : Int → Int → Int → Int) (P b : Int) (q : Y → Nat) (i : Y) :=
  (f P b (q i : Int)).toNat

def promised (A : Layout X Y) (I : Index Y h) (G : Graph X) (n W : Nat)
    (o : X) (P b : Int) :=
  ∃ δ K L, Realizes G δ ∧ Aligned δ (fun x => δ x o) P b K L ∧
    P ≤ (size n : Int) ∧ light I (edge A (rough P K)) n W ∧
      light I (edge A (short b K L)) n W

variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (z : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def fixed (P b : Int) (w : Y → Int) (p : X → Int) :=
  let a := Average.recover S ok d z sparse W small w p
  let q := data S.darts a.out
  (table S ok d z small sparse P b p (transform coarse P b q)
    (transform fine P b q)).add (a.work+11)

variable (r : Realizes G δ) (toward : ∀ x, Shortest G x o (p x))
    (e : Reduction A w G (universal n) n)
    (t : Aligned δ p P b K L) (u : P ≤ (size n : Int))
    (i : light S.darts (edge A (rough P K)) n W)
    (j : light S.darts (edge A (short b K L)) n W)

include z in
theorem extra {a : Meter (Array Int)} {v : Meter (X → Int)}
    (ca : Power (base n) a.work (lastBudget+150))
    (cv : Profile (slack δ p) p v.out ∧ Power (base n) v.work (Divide.expansionBudget n W+80)) :
    let y := v.add (a.work+11)
    Profile (slack δ p) p y.out ∧ Power (base n) y.work (Divide.expansionBudget n W+100) := by
  refine ⟨cv.1,?_⟩
  have := cv.2
  change Power _ (a.work+11+v.work) _
  have f := (capacious z).toBase
  power_setup f
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

include r toward e t u

theorem prepared (I : Index X n) : Range δ p n P :=
  ⟨u,offset r toward e I,r.self,fun x y => (limit r toward t I e x y).2.1,
    fun x y => (limit r toward t I e x y).1⟩

include i j

theorem ready (a : ∀ i, (q i : Int) = onEdge A δ p i) :
    Ready A S.darts n W (transform coarse P b q) (rough P K) ∧
    Ready A S.darts n W (transform fine P b q) (short b K L) := by
  have bnd := limit r toward t S.vertices e
  have eq (v) :
      coarse P b (q v) = rough P K (A.End v) (A.vertex v) ∧
      fine P b (q v) = short b K L (A.End v) (A.vertex v) := by
    rw [a]
    exact read t.pos t.gap (t.direct _ _) (t.low _ _) (t.high _ _)
  have c : transform coarse P b q = edge A (rough P K) :=
    funext fun v => congrArg Int.toNat (eq v).1
  have l : transform fine P b q = edge A (short b K L) :=
    funext fun v => congrArg Int.toNat (eq v).2
  rw [c,l]
  obtain ⟨r₁,r₂⟩ := networks r toward t S.vertices e
  have u₁ := t.gap
  refine ⟨⟨r₁,fun v => Int.toNat_of_nonneg (bnd (A.End v) (A.vertex v)).2.2.1.1,
      fun v => ?_,i⟩,
    ⟨r₂,fun v => Int.toNat_of_nonneg (bnd (A.End v) (A.vertex v)).2.2.2.1,
      fun v => ?_,j⟩⟩
  all_goals
    have v := bnd (A.End v) (A.vertex v)
    unfold universal at v
    unfold edge allowance
    unfold size at *
    omega

include z in
theorem fixed_spec :
    let y := fixed S ok d z small sparse P b w p
    Profile (slack δ p) p y.out ∧ Power (base n) y.work (Divide.expansionBudget n W+100) := by
  let a := Average.recover S ok d z sparse W small w p
  let q := data S.darts a.out
  let v := table S ok d z small sparse P b p (transform coarse P b q) (transform fine P b q)
  have l := recover_spec S ok d z small sparse r toward e
  obtain ⟨m,g⟩ := ready S r toward e t u i j l.1
  have y := table_spec S ok d z small sparse t (prepared r toward e t u S.vertices) m g
  exact extra z (a:=a) (v:=v) l.2.2 y

end Diameter.Phase
