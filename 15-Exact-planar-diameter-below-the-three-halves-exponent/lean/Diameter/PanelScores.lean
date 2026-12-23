module

public import Diameter.MiddleNames

@[expose] public section

/-!
# From the last genuine port to original scores

Both inequalities are needed. In particular the prefix of a shortest
path ending at the last port may use any number of earlier excursions.
-/

namespace Diameter

def score {V : Type} (δ : V → V → Int) (bonus : Reward V) (x y : V) := (bonus.fromSource x).value y (δ x y)

namespace Opening

open Planar.QCircuit

variable {X Y F U : Type} {G : Layout X Y} {u v : Patch G} {face : Y → F}
  {n h f m k : Nat} {o : Origin G} {r : Gallery u face n} {p : u.p.F}
  {δ : o.Point → o.Point → Int} {bonus : Reward o.Point}
  {x : o.Point}

def coversPanel (o : Origin G) (r : Gallery u face n) (p : u.p.F)
    (v : Patch G) (x y : o.Point) :=
  u.inside x.val ∧ ∃ e : Target o r p v, Target.point e = y

namespace Panel

variable (l : Panel r o p k) (S : G.Sphere face n h f)
  (metric : Realizes o.original δ) (faith : o.Exact)

def globalWeight (δ : o.Point → o.Point → Int) (src : U → o.Point) (x : U)
    (i : Fin l.sites.b) := δ (src x) (l.source i)

include S metric faith

theorem pays (z : Target o r p v) (inChild : u.inside x.val) (Z : Int) :
    Z ≤ score δ bonus x (Target.point z) ↔
    ∀ i, Z ≤ (bonus.fromSource x).value (Target.point z) (δ x (l.source i) + l.dist z.val i) := by
  obtain ⟨⟨j,_,_,left,right,e⟩,best⟩ := Target.split S faith inChild z (metric x (Target.point z))
  constructor
  · intro le i
    exact Int.le_trans le ((bonus.fromSource x).nondec (Target.point z) (best (l.sites.ix.val i) _ _
      (metric _ _).1 (l.shortest _ _).1))
  intro all
  have t := all (l.sites.ix.key j)
  rw [source,dist,l.sites.ix.left] at t
  rw [score,e,left.agree (metric _ _),right.agree (l.shortest _ _)]
  exact t

theorem supported {v : Patch G}
    (z : Target o r p v) (inChild : u.inside x.val) : 0 < l.sites.b := by
  obtain ⟨⟨j,_⟩,_⟩ := Target.split S faith inChild z (metric x (Target.point z))
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (l.sites.ix.key j).isLt

theorem issue (I : Index (Live o u) m) (src : U → o.Point) (back : Live o u → U)
    (e : ∀ x, src (back x) = Live.place x) (g : U → Meter Int) {C : Nat}
    (hit : ∀ x, l.Answer (l.globalWeight δ src) (fun z : Target o r p v => z.val)
      ((bonus.along Target.point).atLabel (bonus.wanted (src x))) x (g x).out ∧ (g x).work ≤ C) :
    let a := Records.emit I Live.place (g ∘ back)
    Records.Valid (score δ bonus) a.out (coversPanel o r p v) ∧
      a.work ≤ m+1+(1+(2+(C+3))*m) ∧ a.out.length = m := by
  refine Records.emit_spec I _ _ ?_ (fun x _ h => Live.full x h.1) (fun x => (hit _).2)
  intro x Z
  rw [Function.comp_apply,(hit _).1 Z]
  simp only [globalWeight,e]
  constructor
  · rintro ⟨t,q⟩
    exact ⟨_,⟨Live.inside x,t,rfl⟩,(l.pays S metric faith t (Live.inside x) Z).mpr q⟩
  rintro ⟨_,⟨_,t,rfl⟩,h⟩
  exact ⟨t,(l.pays S metric faith t (Live.inside x) Z).mp h⟩

end Panel
end Opening
end Diameter
