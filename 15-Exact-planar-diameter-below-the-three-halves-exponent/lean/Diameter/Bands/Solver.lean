module

public import Diameter.Bands.Relabel

@[expose] public section

/-!
# Testing connectivity, computing the result and widening it
-/

namespace Diameter.Instance

open Bands Planar.QCircuit Meter Analysis Signed

variable {n h f : Nat} (g : Instance n h f) {ss : Scales} (l : g.Banded ss)

def widenAll (ss : Scales) (a : Int × List Int) :=
  let d := decode ss a.1
  let t := batch a.2 (decode ss)
  (⟨(d.out,t.out),d.work+t.work+3⟩ : Meter (Int × List Int))

def solveBands : Meter (Int × List Int) :=
  let t := g.components
  if c : t.out = 1 then
    let a := g.rebuild ss
    let z := a.out.solveDirected (g.rebuilt l c)
    (widenAll ss z.out).add (t.work+a.work+z.work+9)
  else ⟨(-1,[]),t.work+6⟩

def bandFee (n h : Nat) := checkFee n h +
  (2+(9*(n.log2+1)+3+4)*h)+3+9+8*(n.log2+1)+1+(1+(2+(8*(n.log2+1)+1))*n)+3

theorem widenFee {d : Int} {xs : List Int} {H : Graph (Fin n)}
    (a : IsReport H d xs) (c : ss.length ≤ n.log2+1) :
    (widenAll ss (d,xs)).work ≤ 8*(n.log2+1)+1+(1+(2+(8*(n.log2+1)+1))*n)+3 := by
  have u : xs.length ≤ n := by
    rcases a with ⟨_,rfl,_⟩|⟨_,_,e,rfl,_⟩
    · exact Nat.zero_le _
    simp
  have k (x) : (decode ss x).work ≤ 8*(n.log2+1)+1 := by rw [decode_work];omega
  exact Nat.add_le_add_right (Nat.add_le_add (k _)
    (Nat.le_trans (batch_cost (xs:=xs) (fun x _ => k x))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _))) _

include l

theorem correctB :
    let a := g.solveBands l
    IsReport g.arcs a.out.1 a.out.2 := by
  rw [solveBands]
  dsimp only
  split
  next c =>
    obtain ⟨δ,σ,m,a,_⟩ := l.trips ((g.testB l).1 c)
    have z := transported (g.validB l) m a (g.related l)
    exact restore (g.validB l) m z a ((g.rebuild ss).out.correctD (g.rebuilt l c))
  next c => exact .inl ⟨rfl,rfl,(g.testB l).2 c⟩

theorem costB {b : Nat} (cap : ∀ c,
    ((g.rebuild ss).out.solveDirected (g.rebuilt l c)).work ≤ b) :
    (g.solveBands l).work ≤ bandFee n h + b := by
  have k (d) : (narrowCost n ss (g.cost d)).work ≤ 9*(n.log2+1)+3 := by
    have := l.count
    unfold narrowCost
    split <;> simp [encode_work] <;> omega
  have v : (g.rebuild ss).work ≤ (2+(9*(n.log2+1)+3+4)*h)+3 :=
    Nat.add_le_add_right (Slots.cost (Index.fin h) k) 3
  have t : g.components.work ≤ checkFee n h := check_cost ..
  rw [solveBands]
  dsimp only
  unfold bandFee
  split
  next c =>
    have a := (g.rebuild ss).out.correctD (g.rebuilt l c)
    have e := widenFee a l.count
    change (widenAll ss ((g.rebuild ss).out.solveDirected (g.rebuilt l c)).out).work ≤ _ at e
    have u := cap c
    rw [add_work]
    omega
  dsimp only; omega

theorem sizeB : h ≤ 6*n := by
  by_cases p : h = 0
  · omega
  let T : g.map.Sphere g.face n h f :=
    ⟨l.sphere (Nat.pos_of_ne_zero p),Index.fin n,Index.fin h,Index.fin f,l.euler⟩
  exact Incidence.linear T l.simple

theorem overhead (b : enough n) : Power (base n) (bandFee n h) (E+200) := by
  have e := allowed b l.small (g.sizeB l)
  power_setup e.space.toBase
  have := e.upper
  have := e.space.toBase.terms e.upper (by decide)
  have := e.darts
  unfold bandFee checkFee Strong.fee Strong.adjCost Scatter.fee Strong.twoFee
    Strong.per Strong.unitFee
  closed_cost

theorem largeB (b : enough n) : Power (base n) (g.solveBands l).work (timeBudget n g.ceiling) := by
  have t := g.overhead l b
  have s : ∀ c, Power (base n)
      ((g.rebuild ss).out.solveDirected (g.rebuilt l c)).work (Divide.expansionBudget n g.ceiling+400) :=
    fun c => (g.rebuild ss).out.largeD (g.rebuilt l c) b
  have p := (capacious b).two
  have v : Power (base n) (base n ^ (Divide.expansionBudget n g.ceiling+400)) (Divide.expansionBudget n g.ceiling+400) := Nat.le_refl _
  exact ((t.add v p).down
    (g.costB l (fun c => (s c).out))).lift p (by
      unfold Divide.expansionBudget timeBudget
      scale_cases (base n) g.ceiling <;> decide)

end Diameter.Instance
