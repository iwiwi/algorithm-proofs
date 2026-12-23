module

public import Diameter.Subdivision

@[expose] public section

/-!
# Solving one panel from the macroblock names alone
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Names Cuts.Frame

variable {X Y F U V : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k j N A : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}
  {ht : X → Nat}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (l : Panel r o p k) {c : Cuts l.sites.b m} {d : Cuts l.sites.b j}
  (g : Cuts.Frame c d) (I : Index V N) (y : V → r.V p) (bonus : Reward V)
  (want : U → Nat) (a : Sizes) (coarse : Sheets U m)

def prepare [Inhabited V] (q : l.Ready m a.R) : Meter (U → Meter Int) :=
  let f := g.refineAll coarse
  let e := l.assemble g I y bonus want a coarse f.out
  (l.far S tri ok e.out a.P q).add (f.work+e.work+6)

def prepareCost (m j N A : Nat) (a : Sizes) :=
  divideCost a.R a.micro a.L j (k+1) + l.arrangeCost m j N a + 6 +
    l.farCost m j N a.R a.Y a.D A a.scale

variable {y bonus a coarse} {w : U → Fin l.sites.b → Int}

theorem prepare_spec [Inhabited V] [Inhabited U] (q : l.Ready m a.R)
    (support : l.Supported a y bonus w ht)
    (valid : a.Valid k m N A) (big : Cuts.Aligned l.place a.T c)
    (small : Cuts.Aligned l.place a.micro d)
    (right : Full c w a.R coarse) (src : U → o.Point)
    (global : ∀ x i, Shortest o.original (src x) (l.source i) (w x i))
    (room : 16*(n+h+f+1) < 2^k) :
    let z := l.prepare S tri ok g I y bonus want a coarse q
    z.work ≤ l.prepareCost m j N A a ∧
    ∀ x, l.Answer w y (bonus.atLabel (want x)) x (z.out x).out ∧ (z.out x).work ≤ oneCost k m a.scale := by
  have mc : a.R < 2^(k+1) := by
    have := Nat.le_trans (Nat.le_mul_of_pos_right a.R c.pos) valid.names
    have : 0 < 2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  obtain ⟨tiny,ct⟩ := g.refine_spec right mc (Cuts.width small valid.micro)
    (l.globalSize S support.grade support.faithful small valid.micro src global)
  obtain ⟨bill,B,v,legal⟩ := l.assembled S g I want support valid big small right tiny room
  obtain ⟨cs,ans⟩ := l.far_spec S tri ok _ q support.bound legal rfl valid.threshold
    valid.count valid.probes
  exact ⟨Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ct bill) _) cs,ans⟩

end Diameter.Opening.Panel
