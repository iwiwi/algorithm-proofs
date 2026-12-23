module

public import Diameter.Many.Time
public import Diameter.Hub.Cut

@[expose] public section

/-!
# The leaf call in a stack of restricted maximum problems
-/

namespace Diameter.Many

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average Phase

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W : Nat}
    {p : X → Int} {Z : X → X → Int} {u : Y → Nat} {I : Index X n}
    {t : Tags} {m : X → Int} {ws : List Layer}

def reward (I : Index X n) (p : X → Int) (t : Tags) : Reward X :=
  ⟨1,fun y => -p y,Slots.atKey I t.1,Slots.atKey I t.2,5*Phase.size n+1⟩

theorem bounds (pc : ∀ x, (p x).natAbs ≤ Phase.size n) (s : legalTags I t) :
    (reward I p t).Bounds (allowance n) := by
  unfold allowance reward
  refine ⟨by dsimp only;omega,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · have := pc x;dsimp only;omega
  · have := pc x;dsimp only;omega
  have nn : n ≤ Phase.size n := by
    by_cases z : n = 0
    · rw [z];exact Nat.zero_le _
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  exact Nat.le_trans (s.1 x) (by omega)

theorem valid (zc : ∀ x y, (Z x y).natAbs ≤ Phase.size n)
    (w : Maxima (slack Z p) (reward I p t) m) :
    Answers I t (Phase.size n) Z (Hub.save I (fun x => m x + p x)).out := by
  intro x v ht
  have eq : v ≤ m x+p x ↔ v-p x ≤ m x := by omega
  simp only [Hub.save,Slots.load,eq]
  rw [w]
  apply exists_congr
  intro y
  have := zc x y
  simp only [Reward.discount,reward,slack,accepts]
  by_cases h : Slots.atKey I t.1 y = Slots.atKey I t.2 x <;>
    simp only [h,ite_true,ite_false,true_and,false_and,iff_false] <;> omega

variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (z : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def call (p : X → Int) (u : Y → Nat) (t : Tags) : Meter (Array Int) :=
  let m := optimize S ok d z small sparse u (reward S.vertices p t)
  let a := Hub.save S.vertices (fun x => m.out x + p x)
  ⟨a.out,m.work+a.work+4⟩

def rows (p : X → Int) (u : Y → Nat) (ws : List Layer) : Meter (X → Int) :=
  let a := solve S.vertices (Phase.size n) (call S ok d z small sparse p u) ws
  ⟨Slots.atKey S.vertices a.out,a.work+2⟩

variable (pc : ∀ x, (p x).natAbs ≤ Phase.size n)
    (zc : ∀ x y, (Z x y).natAbs ≤ Phase.size n)
    (ready : Ready A S.darts n W u (slack Z p))

include pc zc ready

theorem call_spec (t : Tags) (s : legalTags S.vertices t) :
    let v := call S ok d z small sparse p u t
    Answers S.vertices t (Phase.size n) Z v.out ∧
      Power (base n) v.work (Divide.expansionBudget n W+80) := by
  let m := optimize S ok d z small sparse u (reward S.vertices p t)
  have w := optimize_spec S ok d z small sparse ready.metric ready.direct
    ready.limit ready.cost (bounds pc s)
  refine ⟨valid zc w.1,?_⟩
  have e : Power (base n) m.work (Divide.expansionBudget n W+60) := w.2
  have := upper z
  have g := (capacious z).toBase
  power_setup g
  apply Power.down _ (Nat.add_le_add_right
    (Nat.add_le_add_left (Hub.save_cost S.vertices (fun x => m.out x + p x)) m.work) 4)
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

theorem rows_spec (v : Valid S.vertices (Phase.size n) ws) (s : smallSet n ws.length) :
    let a := rows S ok d z small sparse p u ws
    (∀ x t, t ≤ a.out x ↔ ∃ y, t ≤ Many.lower S.vertices Z ws x y) ∧
      Power (base n) a.work (Divide.expansionBudget n W+25860) := by
  have g := (capacious z).toBase
  have h := solve_spec (get:=call S ok d z small sparse p u)
    (C:=base n^(Divide.expansionBudget n W+80)) (fun t a =>
      call_spec S ok d z small sparse pc zc ready t a) v (Z:=Z) (fun x y => by have := zc x y;omega)
  refine ⟨h.1,?_⟩
  have a := (cost (W:=W) z s).down h.2
  exact (a.add (Power.cap g.two) g.two).lift g.two (by unfold Divide.expansionBudget; scale_cases (base n) W <;> decide)

end Diameter.Many
