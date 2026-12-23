module

public import Diameter.DiskPlan

@[expose] public section

/-!
# Issuing one score per real source on a nonempty panel
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Names

variable {X Y F U : Type} {G : Layout X Y} {u v : Patch G} {face : Y → F}
  {n h f k A L : Nat} {o : Origin G} {r : Gallery u face n} {p : u.p.F}
  {δ : o.Point → o.Point → Int} {ht : X → Nat}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (l : Panel r o p k) (a : Sizes) (clear : Clear a n h f k)
  (I : Index (Live o u) L) (back : Live o u → U)
  (gen : ∀ {m}, Cuts l.sites.b m → Meter (Sheets U m))
  (bonus : Reward o.Point)

def run (src : U → o.Point) (g : l.Grid a) (T : Enumeration (Target o r p v)) (live : 0 < T.n) :
    Meter (Records o.Point) :=
  letI : Inhabited (Target o r p v) := ⟨T.ix.val ⟨0,live⟩⟩
  let b := gen g.c
  let q := l.prepare S tri ok g.frame T.ix Subtype.val (bonus.along Target.point)
    (bonus.wanted ∘ src) a b.out (l.readyGrid S g clear)
  (Records.emit I Live.place (q.out ∘ back)).add (b.work+q.work+6)

def runPrice (L m j N A : Nat) (pay : Nat → Nat) :=
  pay m+l.prepareCost m j N A a+6+(L+1+(1+(2+(oneCost k m a.scale+3))*L))

def Provides (src : U → o.Point) (δ : o.Point → o.Point → Int) (pay : Nat → Nat) :=
  ∀ {m} (c : Cuts l.sites.b m), Cuts.Aligned l.place a.T c →
    Full c (l.globalWeight δ src) a.R (gen c).out ∧ (gen c).work ≤ pay m

variable {a bonus} {src : U → o.Point} {pay : Nat → Nat}

theorem run_spec [Inhabited U] (g : l.Grid a) (T : Enumeration (Target o r p v))
    (live : 0 < T.n) (data : Costs o δ bonus a ht n h) (fits : Fits a k h v.p.h A)
    (place : ∀ x, src (back x) = Live.place x) (names : l.Provides a gen src δ pay) :
    let w := l.run S tri ok a clear I back gen bonus src g T live
    Records.Valid (score δ bonus) w.out (coversPanel o r p v) ∧
      w.work ≤ l.runPrice a L g.m g.j T.n A pay ∧ w.out.length = L := by
  letI : Inhabited (Target o r p v) := ⟨T.ix.val ⟨0,live⟩⟩
  obtain ⟨right,cost⟩ := names g.c g.big
  have test := l.prepare_spec S tri ok g.frame T.ix (bonus.wanted ∘ src) (l.readyGrid S g clear)
    (l.support S (v:=v) data src) (fits _ (g.max l S) _ (Target.size S.vertices T))
    g.big g.small right src (fun x i => data.metric (src x) (l.source i)) clear.room
  obtain ⟨valid,c,len⟩ := l.issue S data.metric data.faith I src back place _ test.2
  exact ⟨valid,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add cost test.1) _) c,len⟩

end Diameter.Opening.Panel
