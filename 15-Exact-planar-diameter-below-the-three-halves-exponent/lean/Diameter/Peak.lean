module

public import Diameter.Ask

@[expose] public section

/-!
# Recovering the exact maximum, including signed target offsets
-/

namespace Diameter

def peak (H : Nat) (test : Int → Meter Bool) : Meter Int :=
  let f (i : Nat) := (test ((i : Int)-H+1)).add 3
  let q := bisect f 0 (4*H)
  ⟨(q.out : Int)-H,q.work+4⟩

def peakCost (k fee : Nat) := 1+(3+fee+1)*k+4

theorem peak_spec {H fee k : Nat} {test : Int → Meter Bool} {P : Int → Prop}
    (cap : 4*H < 2^k) (lo : P (-(H : Int))) (hi : ∀ Z, P Z → Z ≤ 3*(H : Int))
    (down : ∀ z Z, z ≤ Z → P Z → P z)
    (ok : ∀ Z, ((test Z).out = true ↔ P Z) ∧ (test Z).work ≤ fee) :
    (∀ Z, Z ≤ (peak H test).out ↔ P Z) ∧ (peak H test).work ≤ peakCost k fee := by
  let f (i : Nat) := (test ((i : Int)-H+1)).add 3
  let p (i : Nat) := (f i).out
  let r := lastPass p (4*H)
  have good : P ((r : Int)-H) := by
    cases eq : r with
    | zero => simpa using lo
    | succ j =>
      have t : p j = true := lastPass_pass (k:=4*H) eq
      rw [show ((j+1 : Nat) : Int)-H = (j : Int)-H+1 by omega]
      exact (ok _).1.mp t
  have top (Z) (q : P Z) : Z ≤ (r : Int)-H := by
    have := hi _ q
    by_cases e : Z ≤ -(H : Int)
    · omega
    let i := (Z+H-1).toNat
    have eq : (i : Int)-H+1 = Z := by unfold i;omega
    have b : p i = true := (ok _).1.mpr (eq.symm ▸ q : P ((i : Int)-H+1))
    have : i < r := lastPass_greatest (k:=4*H) (by omega) b
    omega
  have equiv (Z) : Z ≤ (r : Int)-H ↔ P Z := ⟨fun le => down _ _ le good,top Z⟩
  obtain ⟨eq,cost⟩ := bisect_spec (p:=f) (fee:=3+fee) cap (Nat.zero_le r)
    (by simpa using lastPass_le p (4*H)) (by
      intro i _ _
      exact ⟨(ok _).1.trans ((equiv _).symm.trans (by omega)),Nat.add_le_add_left (ok _).2 _⟩)
  exact ⟨by change ∀ Z, Z ≤ ((bisect f 0 (4*H)).out : Int)-H ↔ _;rw [eq];exact equiv,
    Nat.add_le_add_right cost _⟩

namespace Cuts.Frame.Scene

open Planar.QCircuit Names Meter

variable {X U : Type} {b m n N l L R Y s A : Nat} {c : Cuts b m} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {B : Book} {z : Sheets X n}
  (e : Scene X U c d N l)

def solve [Inhabited X] : Meter (U → Pairs → Meter Int) :=
  let a := e.install
  let t := e.a.cuts.children
  ⟨fun u es => peak (Reward.span e.a.H) (e.query a.out u t.out es),a.work + t.work + 5⟩

def solveCost (k Y b N R D A m n : Nat) (v : Scale) :=
  setupCost k Y b N v.macroWidth v.names R v.options v.extent D A m + 2 + Scatter.fee m k n + 5

def searchCost (k m : Nat) (v : Scale) :=
  peakCost k (trialCost k v.steps (v.bands+v.steps) m)

variable {e} [Inhabited X] (a : e.Legal B z f w L R Y s)
  (pos : 0 < e.D) (cap : N ≤ A*e.D)
  (room : e.scale.steps*(4*m) < 2^e.a.k)
include a pos cap room

theorem Legal.solved :
    e.solve.work ≤ solveCost e.a.k Y b N R e.D A m n e.scale ∧
    ∀ u es, es.length ≤ 2*m → (∀ x, SparseCells c es (fun j => w u j + f x j)) →
      (∀ Z, Z ≤ (e.solve.out u es).out ↔ e.ExistsFar f w u Z) ∧
      (e.solve.out u es).work ≤ searchCost e.a.k m e.scale := by
  obtain ⟨installed,cs⟩ := a.installed pos cap
  have s : m ≤ 2^e.a.k := by have := Nat.le_mul_of_pos_left (4*m) a.steps;omega
  have g := a.big
  rw [a.width] at g
  obtain ⟨cover,ct⟩ := e.a.cuts.children_spec g a.fine a.steps s
  refine ⟨Nat.add_le_add_right (Nat.add_le_add cs ct) _,?_⟩
  intro u es small cells
  refine peak_spec (by have := a.data.room;omega) ?_ ?_ ?_
    (fun Z => query_spec u Z installed room small cells cover s)
  · refine ⟨default,fun j => ?_⟩
    have := a.data.localBound.low default j
    have := a.data.weightBound.low u j
    have := (a.data.bonus.atLabel (e.a.want u)).extra default
    have := Reward.span_ge e.a.H
    apply Int.le_trans _ ((e.a.bonus.atLabel (e.a.want u)).nondec default (a:=0) (by omega))
    simp only [Reward.value,Reward.gain,Int.mul_zero,Int.zero_add]
    omega
  · rintro Z ⟨x,h⟩
    let j := c.lo ⟨0,c.pos⟩
    have := h j
    have := a.data.localBound.high x j
    have := a.data.weightBound.high u j
    have := a.data.weightBound.low u j
    have := a.data.localBound.low x j
    exact Int.le_trans (h j) ((a.data.bonus.atLabel (e.a.want u)).range x (by omega) (by omega)).2
  rintro z Z le ⟨x,h⟩
  exact ⟨x,fun j => Int.le_trans le (h j)⟩

end Cuts.Frame.Scene
end Diameter
