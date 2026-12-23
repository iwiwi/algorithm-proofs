module

public import Diameter.Signed.Test
public import Diameter.Average.Full
public import Diameter.Driver

@[expose] public section

/-!
# Discharging the hypotheses from the directed input
-/

namespace Diameter.Instance

open Planar.QCircuit Analysis Signed

variable {n h f : Nat} (g : Instance n h f)

/-- Input conditions shared by all directed reductions. -/
structure Support : Prop where
  simple : g.map.Simple
  embedding : h = 0 → n = 1 ∧ f = 1
  sphere : 0 < h → g.map.Valid g.face
  euler : 2*(n+f) = h+4
  bounds : ∀ d, g.cost d = (absent n : Int) ∨ (g.cost d).natAbs ≤ n*n
  small : g.ceiling^Analysis.wider ≤ n
  safe : ∀ x c, Walk g.arcs x x c → 0 ≤ c

theorem Directed.support {g : Instance n h f} (l : g.Directed) : g.Support :=
  ⟨l.simple,l.embedding,l.sphere,l.euler,l.bounds,l.small,l.safe⟩

variable (l : g.Support)

def sphereD (p : 0 < h) : g.map.Sphere g.face n h f :=
  ⟨l.sphere p,Index.fin n,Index.fin h,Index.fin f,l.euler⟩

include l

theorem sizeD (p : 0 < h) : h ≤ 6*n := Incidence.linear (g.sphereD l p) l.simple

theorem positiveD : 0 < n := by
  by_cases z : h = 0
  · rw [(l.embedding z).1];decide
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (g.map.vertex ⟨0,Nat.pos_of_ne_zero z⟩).isLt

theorem priceBounds (d : Fin h) :
    -(absent n : Int) ≤ g.cost d ∧ g.cost d ≤ (absent n : Int) := by
  have m : n*n ≤ absent n :=
    Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (g.positiveD l))
  rcases l.bounds d with e|e <;> omega

theorem realBound (x y c) (e : g.arcs x y c) : c ≤ (↑(n*n) : Int) := by
  obtain ⟨d,a,_,_,rfl⟩ := e
  have := (l.bounds d).resolve_left a
  omega

theorem reduce (full : Reaches g.arcs) :
    Reduction g.map g.cost g.arcs (2*(n*(n*n))) n where
  sub := Price.subset _ _ _
  real := Price.completed (Index.fin n) full (g.realBound l) (Nat.le_succ _)
  trips := by
    intro d
    obtain ⟨_,u⟩ := full (g.map.End d) (g.map.vertex d)
    obtain ⟨_,v⟩ := full (g.map.vertex d) (g.map.End d)
    obtain ⟨_,p,a⟩ := u.bounded (Index.fin n) (g.realBound l)
    obtain ⟨_,q,b⟩ := v.bounded (Index.fin n) (g.realBound l)
    exact ⟨_,_,p,q,by omega⟩
  full := full
  safe := l.safe
  small := g.realBound l

theorem oneD (z : h = 0) : IsReport g.arcs 0 [0] := by
  have e := (l.embedding z).1
  have u (x y : Fin n) : x = y := by omega
  let x : Fin n := ⟨0,g.positiveD l⟩
  have d (x y : Fin n) : Shortest g.arcs x y 0 := by
    rw [u x y]
    exact ⟨.nil _,l.safe y⟩
  refine .inr ⟨Int.le_refl _,⟨fun i j => ⟨_,(d i j).1,Int.le_refl _⟩,
    x,x,d x x⟩,fun _ => 0,?_,?_⟩
  · exact (show ∀ m : Nat, m = 1 → [0] = List.ofFn (fun _ : Fin m => (0:Int))
      from by rintro _ rfl; simp [List.ofFn_succ]) n e
  exact fun y => ⟨fun a => ⟨_,(d y a).1,Int.le_refl _⟩,x,d y x⟩

omit l
variable (t : g.Directed)
include t

theorem mean (p : 0 < h) (full : Reaches g.arcs) :
    Average.average g.map (g.sphereD t.support p).darts g.arcs n g.ceiling := by
  obtain ⟨δ,r,s,a,b,u⟩ := t.trips full
  refine ⟨δ,r,s,a,b,?_⟩
  change sumOf (Average.trips g.map δ) (Index.fin h).list ≤ _
  rw [sumOf,Index.list,List.map_ofFn]
  exact u

def finiteLarge (p : 0 < h) (b : enough n) :=
  Average.run (g.sphereD t.support p) t.simple.1 ⟨0,p⟩ b t.small (g.sizeD t.support p)
    (w:=g.cost) (fun d => (g.priceBounds t.support d).1) (fun d => (g.priceBounds t.support d).2)

theorem finiteLarge_spec (p : 0 < h) (b : enough n) (full : Reaches g.arcs) :
    let z := g.finiteLarge t p b
    IsReport g.arcs z.out.1 z.out.2 ∧ Power (base n) z.work (Divide.expansionBudget n g.ceiling+300) :=
  Average.run_spec (g.sphereD t.support p) t.simple.1 ⟨0,p⟩ b t.small (g.sizeD t.support p)
    (g.reduce t.support full) (g.mean t p full) (fun d => (g.priceBounds t.support d).1)
    (fun d => (g.priceBounds t.support d).2)

end Diameter.Instance
