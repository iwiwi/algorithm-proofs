module

public import Diameter.Signed.Direct
public import Diameter.Problem

@[expose] public section

/-!
# One program on all legal nonnegative inputs

The sphere fields are proof arguments. The only numberings used by
the program at the input are the identity numberings.
-/

namespace Diameter

open Planar.QCircuit Analysis

namespace Instance

variable {n h f : Nat} (g : Instance n h f) (l : g.Legal)

def numbered (p : 0 < h) : g.map.Sphere g.face n h f :=
  ⟨l.sphere p,Index.fin n,Index.fin h,Index.fin f,l.euler⟩

include l

theorem few (p : 0 < h) : h ≤ 6*n := Incidence.linear (g.numbered l p) l.simple

theorem one (q : h = 0) : IsDiameter g.graph (some 0) ∧ IsReport g.graph 0 [0] := by
  have e := (l.embedding q).1
  have u (x y : Fin n) : x = y := by omega
  let x : Fin n := ⟨0,by omega⟩
  have d (x y : Fin n) : Shortest g.graph x y 0 := by
    rw [u x y]
    refine ⟨.nil _,?_⟩
    intro c t
    cases t with
    | nil => exact Int.le_refl _
    | step e =>
      obtain ⟨d,_⟩ := e
      have := d.isLt
      omega
  have ok : IsDiameter g.graph (some 0) :=
    ⟨fun i j => ⟨_,(d i j).1,Int.le_refl _⟩,x,x,d x x⟩
  refine ⟨ok,.inr ⟨Int.le_refl _,ok,fun _ => 0,?_,?_⟩⟩
  · exact (show ∀ m : Nat, m = 1 → [0] = List.ofFn (fun _ : Fin m => (0:Int))
      from by rintro _ rfl; simp [List.ofFn_succ]) n e
  exact fun y => ⟨fun a => ⟨_,(d y a).1,Int.le_refl _⟩,x,d y x⟩

def mainBranch (p : 0 < h) (q : enough n) : Meter (Fin n → Int) :=
  solveOriginal (Reward.units (fun _ => 0)) ⟨0,p⟩ (g.numbered l p) l.simple.1 (w:=g.cost)
    (fun d => (l.bounds d).1) (fun d => (l.bounds d).2) (allowed q l.small (g.few l p))

def startup (n h f : Nat) := 10*(n+h+f+1)+100*(width n+1)

def solve : Meter (Int × List Int) :=
  if p : 0 < h then
    let a := if q : enough n then g.mainBranch l p q
      else Signed.direct g.map (Index.fin n) (Index.fin h) g.cost (fun _ => 0)
    (Signed.result (Index.fin n) (fun _ => 0) a).add (startup n h f)
  else ⟨(0,[0]),5⟩

theorem main_ok (p : 0 < h) (q : enough n) {δ : Fin n → Fin n → Int}
    (m : Realizes g.graph δ) :
    Signed.Profile δ (fun _ => 0) (g.mainBranch l p q).out ∧
      Power (base n) (g.mainBranch l p q).work (solverBudget+loss (base n) g.ceiling+20) := by
  obtain ⟨r,t⟩ := solveOriginal_spec (Reward.units (fun _ => 0))
    ⟨0,p⟩ (g.numbered l p) l.simple.1 (w:=g.cost) (fun d => (l.bounds d).1)
    (fun d => (l.bounds d).2) (allowed q l.small (g.few l p)) m (Reward.unit_bounds _ (by simp))
  refine ⟨?_,t⟩
  simpa [mainBranch,Signed.Profile,Reward.unit_from,Reward.unit_value] using r

theorem correct :
    let z := g.solve l
    IsDiameter g.graph (some z.out.1) ∧ IsReport g.graph z.out.1 z.out.2 := by
  rw [solve]
  split
  next p =>
    obtain ⟨δ,m⟩ := realizes (g.numbered l p) (w:=g.cost) (fun d => (l.bounds d).1)
    have step {a : Meter (Fin n → Int)} (r : Signed.Profile δ (fun _ => 0) a.out) :
        let z := Signed.result (Index.fin n) (fun _ => 0) a
        IsDiameter g.graph (some z.out.1) ∧ IsReport g.graph z.out.1 z.out.2 := by
      have ok := Signed.result_spec (D:=g.graph) (a:=a) (g.map.vertex ⟨0,p⟩)
        (by simp; exact m) r
      refine ⟨?_,ok⟩
      rcases ok with ⟨_,_,u,v,bad⟩|⟨_,a,_⟩
      · exact False.elim (bad _ (m u v).1)
      exact a
    dsimp only [Meter.add_out]
    apply step
    split
    next q => exact (g.main_ok l p q m).1
    exact (Signed.direct_spec (Index.fin n) (Index.fin h) (fun _ => 0)
      (w:=g.cost) (fun d => (l.bounds d).1) m).1
  exact g.one l (by omega)

theorem startup_bound (q : enough n) (p : 0 < h) :
    Power (base n) (startup n h f) (E+100) := by
  have a := allowed q l.small (g.few l p)
  power_setup a.space.toBase
  have := a.upper
  have := a.darts
  have := a.darts.down (numbers (g.numbered l p)).2
  unfold startup
  closed_cost

theorem large_bound (q : enough n) :
    Power (base n) (g.solve l).work (solverBudget+loss (base n) g.ceiling+200) := by
  rw [solve]
  split
  next p =>
    dsimp only [Meter.add_work,dite_eq_left q]
    obtain ⟨δ,m⟩ := realizes (g.numbered l p) (w:=g.cost) (fun d => (l.bounds d).1)
    have r := (g.main_ok l p q m).2
    have t := Signed.result_cost (Index.fin n) (fun _ => 0) (g.mainBranch l p q)
      (g.map.vertex ⟨0,p⟩)
    apply Power.down _ (Nat.add_le_add_left t (startup n h f))
    have := g.startup_bound l q p
    have := upper q
    have b := (capacious q).toBase
    power_setup b
    scale_cases (base n) g.ceiling <;> closed_cost
  exact (Power.cap (Nat.le_trans (by decide) (capacious q).big)).lift (capacious q).two
    (by scale_cases (base n) g.ceiling <;> decide)

def basicFee (n h : Nat) := Signed.directFee n h + 3*n + 3*n + 4

theorem small_bound (q : ¬enough n) :
    (g.solve l).work ≤ startup n h f+basicFee n h := by
  rw [solve]
  split
  next p =>
    dsimp only [Meter.add_work,dite_eq_right q]
    obtain ⟨δ,m⟩ := realizes (g.numbered l p) (w:=g.cost) (fun d => (l.bounds d).1)
    have t := Signed.direct_spec (Index.fin n) (Index.fin h) (fun _ => 0)
      (w:=g.cost) (fun d => (l.bounds d).1) m
    apply Nat.add_le_add_left
    apply Nat.le_trans (Signed.result_cost _ _ _ (g.map.vertex ⟨0,p⟩))
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right t.2 _) _) _
  change 5 ≤ _
  unfold startup
  omega

end Instance
end Diameter
