module

public import Diameter.Peak

@[expose] public section

/-!
# Farthest targets of an opened panel

The diagram is built once per source. All comparisons in the bit search
reuse its pairs. Only the charges for the threshold sweep are repeated.
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Names Cuts.Frame

variable {X Y F U V : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k P R j N Y₀ s L A : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (l : Panel r o p k) {c : Cuts l.sites.b m} {d : Cuts l.sites.b j}
  (e : Scene V U c d N l.rim.m)

def far [Inhabited V] (P : Nat) (q : l.Ready m R) : Meter (U → Meter Int) :=
  let a := l.diagrams S tri ok e.a.cuts.big e.columns P e.a.H q
  let t := e.solve
  ⟨fun x =>
    let g := a.out x
    (t.out x g.out).add (g.work + 3),a.work + t.work + 3⟩

def farCost (m j N R Y₀ D A : Nat) (scale : Scale) :=
  l.priceAll m R + Scene.solveCost k Y₀ l.sites.b N R D A m j scale + 3

def oneCost (k m : Nat) (scale : Scale) :=
  Fan.queryCost m k + 3 + Scene.searchCost k m scale

def Answer (w : U → Fin l.sites.b → Int) (y : V → r.V p) (bonus : Reward V)
    (x : U) (z : Int) :=
  ∀ Z, Z ≤ z ↔ ∃ v, ∀ i, Z ≤ bonus.value v (w x i + l.dist (y v) i)

theorem far_spec [Inhabited V] [Inhabited U] {z : Sheets V j} {B : Book}
    {w : U → Fin l.sites.b → Int} {y : V → r.V p}
    (q : l.Ready m R) (bound : ∀ d, o.w d ≤ (P : Int))
    (a : e.Legal B z (l.rows y) w L R Y₀ s) (key : e.a.k = k)
    (pos : 0 < e.D) (cap : N ≤ A*e.D) (room : e.scale.steps*(4*m) < 2^k) :
    let z := l.far S tri ok e P q
    z.work ≤ l.farCost m j N R Y₀ e.D A e.scale ∧
    ∀ x, l.Answer w y (e.a.bonus.atLabel (e.a.want x)) x (z.out x).out ∧ (z.out x).work ≤ oneCost k m e.scale := by
  have dia := l.diagrams_spec S tri ok e.a.cuts.big q a.right
    ⟨a.data.weightBound.low,a.data.weightBound.high⟩ bound
  obtain ⟨cost,query⟩ := a.solved pos cap (by rw [key];exact room)
  rw [key] at cost
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (dia default).1 cost) _,?_⟩
  intro x
  obtain ⟨_,v,small,cells⟩ := dia x
  obtain ⟨answer,tc⟩ := query x _ small (fun i => cells (y i))
  rw [key] at tc
  exact ⟨answer,Nat.add_le_add (Nat.add_le_add_right v _) tc⟩

end Diameter.Opening.Panel
