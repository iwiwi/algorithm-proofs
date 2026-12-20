module

public import Coord.Redraw

/-!
# A common quantile for a local transition

The function `draw` implements all requested thresholds on one coordinate.
Variable levels are rounded down by less than one atom. Pointwise order
survives rounding, including equality with any pre-existing Boolean bit.
-/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

def card : Nat := 46700000000000000000000
def grain : Rat := 1/46700000000000000000000
def bucket (p : Rat) := pick (card+1) ((card : Rat)*p)
def rounded (p : Rat) := (bucket p : Rat) / (card : Rat)

def exactGrid (p : Rat) : Prop := rounded p = p

theorem bucket_bounds {p : Rat} (hp : unit p) :
    bucket p ≤ card ∧ rounded p ≤ p ∧ p ≤ rounded p + grain := by
  have h : slice (card+1) (bucket p) ((card : Rat)*p) :=
    pick_spec (by omega) (by have := hp.1; unfold card; grind) (by have := hp.2; unfold card; grind)
  refine ⟨Nat.le_of_lt_succ h.1,?_⟩
  have hh := h.2
  unfold rounded grain; unfold card at hh ⊢
  constructor <;> grind

theorem bucket_mono {p q : Rat} (hpq : p ≤ q) : bucket p ≤ bucket q := by
  have h : ((card : Rat)*p).floor < ((card : Rat)*q).floor+1 := by
    apply Rat.intCast_lt_intCast.mp
    have h1 := Rat.floor_le ((card:Rat)*p)
    have h2 := Rat.lt_floor_add_one ((card:Rat)*q)
    have h3 := Rat.mul_le_mul_of_nonneg_left hpq (show 0 ≤ (card:Rat) by decide)
    grind
  unfold bucket pick; omega

def raw (o : Bool) (x : Atom) (p : Rat) :=
  thresh (bucket p) (if o then revSeed x else x)

theorem raw_order {o : Bool} {x y : Atom} {p q : Rat} (hxy : orient o x y ≤ orient o y x)
    (hpq : p ≤ q) : raw o x p = true → raw o y q = true := by
  have h : (if o then revSeed x else x) ≤ (if o then revSeed y else y) := by
    cases o
    · exact hxy
    · change y ≤ x at hxy
      change 46699999999999999999999-x.val ≤ 46699999999999999999999-y.val
      exact Nat.sub_le_sub_left hxy _
  intro hx
  exact thresh_le_mono (bucket_mono hpq) _ (ib_imp.mp (thresh_mono _ h) hx)

theorem raw_zero (o : Bool) (x : Atom) : raw o x 0 = false := by
  have e : bucket 0 = 0 := by decide +kernel
  simp only [raw,e,thresh,Nat.sub_zero,decide_eq_false_iff_not]
  exact Nat.not_le.mpr (Fin.isLt _)

theorem raw_one (o : Bool) (x : Atom) : raw o x 1 = true := by
  have e : bucket 1 = 46700000000000000000000 := by decide +kernel
  simp [raw,e,thresh]

theorem raw_bool (o : Bool) (x : Atom) (a : Bool) : raw o x (indBool a) = a := by
  cases a
  · exact raw_zero _ _
  · exact raw_one _ _

theorem raw_uniform (o : Bool) {p : Rat} (hp : unit p) :
    sumFinRat (fun v => unifLaw v * indBool (raw o v p)) = rounded p := by
  have h := unifLaw_thresh (bucket_bounds hp).1
  cases o
  · exact h
  · exact Eq.trans (unifLaw_rev (fun v => indBool (thresh (bucket p) v))) h

variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {μ : Law S} {u v : Amount S}

def draw (o : Bool) (i : Fin S) (u : Amount S) : Obs S :=
  fun x => raw o (x i) (u x)

theorem draw_le (o : Bool) (i : Fin S) {x : World S} (hv : u x ≤ v x) :
    draw o i u x = true → draw o i v x = true :=
  raw_order (o:=o) (x:=x i) (y:=x i) (Fin.le_refl _) hv

theorem level_draw (hi : c.fresh i) (hu : Level c o u) : Good c.next o (draw o i u) := by
  refine ⟨fun x y he => ?_,fun x y he => raw_order (he i) (hu.rising x y he)⟩
  unfold draw; rw [hi.read he,hu.visible x y he.back]

theorem avg_draw {x : World S} (hu : unit (u x)) (hf : ∀ v, u (setCoord x i v) = u x) (o : Bool) :
    avg i (fun w => indBool (draw o i u w)) x = rounded (u x) := by
  unfold avg draw
  apply Eq.trans _ (raw_uniform o hu)
  apply sumFinRat_congr; intro v; simp only [hf,setCoord,↓reduceIte]

theorem E_draw (hm : IsLaw μ) (hun : μ i = unifLaw)
    (hi : c.fresh i) (hu : Seen c u) (h1 : ∀ x, unit (u x)) (o : Bool) :
    P μ (draw o i u) = E μ (fun x => rounded (u x)) := by
  refine Eq.trans (E_avg hm hun (fun ω => indBool (draw o i u ω))).symm ?_
  apply expProd_congr
  intro x
  exact avg_draw (u:=u) (x:=x) (i:=i) (h1 x) (hu.free (Nat.le_of_eq hi.1.symm) x) o

def Near (x y : Rat) : Prop := y-grain ≤ x ∧ x ≤ y+grain

theorem Near.refl (x : Rat) : Near x x := by unfold Near grain; constructor <;> grind

theorem Near.of_eq {x y : Rat} (h : x = y) : Near x y := h ▸ Near.refl x

theorem draw_mean (hm : IsLaw μ) (hun : μ i = unifLaw) (hi : c.fresh i)
    (hu : Seen c u) (h1 : ∀ x, unit (u x)) (o : Bool) :
    Near (P μ (draw o i u)) (E μ u) := by
  rw [E_draw hm hun hi hu h1 o]
  have hleft := expProd_mono μ (fun i => (hm i).1) u (fun x => rounded (u x)+grain)
    (fun x => (bucket_bounds (h1 x)).2.2)
  rw [expProd_add,expProd_const μ hm] at hleft
  have hright := expProd_mono μ (fun i => (hm i).1) (fun x => rounded (u x)) u
    (fun x => (bucket_bounds (h1 x)).2.1)
  have hg : 0 ≤ grain := by decide +kernel
  unfold Near E; constructor <;> grind

theorem draw_exact (hm : IsLaw μ) (hun : μ i = unifLaw) (hi : c.fresh i)
    (hu : Seen c u) (h1 : ∀ x, unit (u x)) (hex : ∀ x, exactGrid (u x)) (o : Bool) :
    P μ (draw o i u) = E μ u := by
  rw [E_draw hm hun hi hu h1 o]
  exact expProd_congr μ _ _ hex

end Coordinated
