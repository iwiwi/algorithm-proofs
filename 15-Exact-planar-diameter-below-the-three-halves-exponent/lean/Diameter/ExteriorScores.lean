module

public import Diameter.PanelModes

@[expose] public section

/-!
# All exterior targets in a parent region

The number of returned records is bounded by the product of the
number of sources and the number of holes, including repetitions.
-/

namespace Diameter.Opening

open Planar.QCircuit Meter

variable {X Y F : Type} {G : Layout X Y} {u v : Patch G} {face : Y → F}
  {n h f k A z t m H : Nat} {o : Origin G} {δ : o.Point → o.Point → Int}
  {ht : X → Nat} {a : Sizes} {bonus : Reward o.Point}

def exterior (u v : Patch G) (x y : o.Point) :=
  u.inside x.val ∧ v.inside y.val ∧ ¬u.inside y.val

namespace Compact

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (q : Compact u face n o k) (a : Sizes) (clear : Clear a n h f k)
  (bonus : Reward o.Point) (v : Patch G)
  (b : Mode o k)

def panels [Inhabited o.Point] : Meter (Records o.Point) :=
  gatherAll q.ps (fun s => q.process S tri ok a clear bonus v b s)

def Limits (A z t E : Nat) :=
  ∀ s : Packet q.r o k, ∀ l, s.l.WithPrice a v q.vs.n A (q.price a b s z t) l → l ≤ E

noncomputable def panelsPrice (u : Patch G) (E : Nat) :=
  1+(3+E+u.p.h)*u.p.holes

variable {a v bonus b} {E : Nat}

theorem panels_spec [Inhabited o.Point] (data : Costs o δ bonus a ht n h)
    (fits : Fits a k h v.p.h A) (legal : Allowed a z t u b) (lim : q.Limits a v b A z t E) :
    let w := q.panels S tri ok a clear bonus v b
    Records.Valid (score δ bonus) w.out (exterior u v) ∧
      w.work ≤ panelsPrice u E ∧ w.out.length ≤ u.p.h*u.p.holes := by
  let g := fun s => q.process S tri ok a clear bonus v b s
  have yes (s) := q.process_spec S tri ok clear s data fits legal
  have rights := Records.collect (l:=q.ps) (f:=g) (r:=fun s => coversPanel o q.r s.p v)
    (fun s _ => (yes s).1)
  have c := gatherAll_cost (xs:=q.ps) (f:=g) (fun s _ => lim s _ (yes s).2.1)
    (fun s _ => Nat.le_trans (yes s).2.2 q.order)
  rw [q.count] at c
  refine ⟨rights.mono ?_,c⟩
  rintro x y ⟨inside,parent,outside⟩
  obtain ⟨s,m,z,eq⟩ := q.outside S (y:=y) parent outside
  exact ⟨s,m,inside,z,eq⟩

end Compact

theorem Clear.opening (q : Clear a n h f k) : space n h f k := by
  have := q.room
  unfold space
  omega

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (a : Sizes) (clear : Clear a n h f k)
  (bonus : Reward o.Point) (v u : Patch G) (b : Mode o k)

def exteriorRun [Inhabited o.Point] : Meter (Records o.Point) :=
  let q := Compact.make S o u clear.opening
  (q.out.panels S tri ok a clear bonus v b).add (q.work+2)

noncomputable def exteriorPrice (u : Patch G) (n h f k H E : Nat) :=
  Compact.fee u n h f k H + 2 + Compact.panelsPrice u E

variable {a bonus b u v} {E : Nat}

theorem exterior_spec [Inhabited o.Point] (data : Costs o δ bonus a ht n h)
    (fits : Fits a k h v.p.h A) (legal : Allowed a z t u b) (big : n+h+f+1 ≤ H)
    (lim : ∀ q : Compact u face n o k, q.Limits a v b A z t E) :
    let w := exteriorRun S tri ok a clear bonus v u b
    Records.Valid (score δ bonus) w.out (exterior u v) ∧
      w.work ≤ exteriorPrice u n h f k H E ∧ w.out.length ≤ u.p.h*u.p.holes := by
  obtain ⟨yes,c,len⟩ := Compact.panels_spec S tri ok _ clear data fits legal
    (lim (Compact.make S o u clear.opening).out)
  exact ⟨yes,Nat.add_le_add (Nat.add_le_add_right (Compact.bill S clear.opening big) _) c,len⟩

end Diameter.Opening
