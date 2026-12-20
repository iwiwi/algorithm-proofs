module

public import Coord.Signals

/-! # Conditioning and change of a coordinate law -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPricePinning SplinePotential Cells

theorem set_twice {S M : Nat} (x : Fin S → Fin M) (i : Fin S) (u v : Fin M) :
    setCoord (setCoord x i u) i v = setCoord x i v := by
  funext j; unfold setCoord; split <;> rfl

theorem set_same {S M : Nat} (x : Fin S → Fin M) (i : Fin S) :
    setCoord x i (x i) = x := by
  funext j; by_cases h : j=i <;> simp [setCoord,h]

theorem set_comm {S M : Nat} (x : Fin S → Fin M) {i j : Fin S} (h : i ≠ j) (u v : Fin M) :
    setCoord (setCoord x i u) j v = setCoord (setCoord x j v) i u := by
  funext w; unfold setCoord; split <;> split <;> grind

theorem sum_indicator {M : Nat} (j : Fin M) (f : Fin M → Rat) :
    sumFinRat (fun i => (if i=j then (1:Rat) else 0) * f i) = f j := by
  rw [sumFinRat_split_one j]
  have hz : sumFinRat (fun i => if i = j then (0 : Rat) else (if i=j then (1:Rat) else 0)*f i) = 0 := by
    rw [sumFinRat_congr _ (fun _ => 0) (fun i => by by_cases hi : i=j <;> simp [hi]), sumFinRat_const]
    grind
  rw [hz]; simp; grind

theorem redraw {S M : Nat} {μ : Fin S → Fin M → Rat} (hm : ∀ i, IsProb (μ i))
    (i : Fin S) (f : (Fin S → Fin M) → Rat) :
    expProd μ f = expProd μ (fun ω => sumFinRat (fun j => μ i j * f (setCoord ω i j))) := by
  have e : ∀ ω, f ω = sumFinRat (fun j => (if ω i=j then (1:Rat) else 0)*f (setCoord ω i j)) := fun ω => by
    rw [sumFinRat_congr _ (fun j => (if j=ω i then (1:Rat) else 0)*f (setCoord ω i j))
       (fun j => by simp only [eq_comm]),sum_indicator,set_same]
  rw [expProd_congr μ f _ e,expProd_sumFin μ hm (fun j ω => (if ω i=j then (1:Rat) else 0)*f (setCoord ω i j)),
      expProd_sumFin μ hm (fun j ω => μ i j*f (setCoord ω i j))]
  apply sumFinRat_congr
  intro j
  rw [expProd_coord_indep μ hm i (fun a => if a=j then 1 else 0) (fun ω => f (setCoord ω i j))
      (fun ω v => by rw [set_twice]),expProd_mul_left]
  rw [sumFinRat_congr _ (fun a => (if a=j then (1:Rat) else 0)*μ i a) (fun a => Rat.mul_comm ..),sum_indicator]

theorem redraw_with {S M : Nat} {μ : Fin S → Fin M → Rat} (hm : ∀ i, IsProb (μ i))
    (i : Fin S) (q : Fin M → Rat) (f : (Fin S → Fin M) → Rat) :
    expProd (fun j => if j=i then q else μ j) f =
    expProd μ (fun ω => sumFinRat (fun v => q v * f (setCoord ω i v))) := by
  have h := expProd_swap_law μ hm i q f
  have e : ∀ ω, sumFinRat (fun v => (q v - μ i v) * f (setCoord ω i v)) =
      sumFinRat (fun v => q v * f (setCoord ω i v)) - sumFinRat (fun v => μ i v * f (setCoord ω i v)) := by
    intro ω; rw [←sumFinRat_sub]; apply sumFinRat_congr; intro v; grind
  rw [expProd_congr _ _ _ e,expProd_sub,←redraw hm] at h; grind

variable {S : Nat} {μ : Law S} {i : Fin S}

def avg (i : Fin S) (f : Amount S) : Amount S :=
  fun ω => sumFinRat (fun v => unifLaw v * f (setCoord ω i v))

theorem E_avg (hm : IsLaw μ) (hi : μ i = unifLaw) (f : Amount S) : E μ (avg i f) = E μ f := by
  have h := redraw hm i f
  rw [hi] at h; exact h.symm

theorem avg_mono {f g : Amount S} (i : Fin S) {x y : World S}
    (h : ∀ v, f (setCoord x i v) ≤ g (setCoord y i v)) : avg i f x ≤ avg i g y :=
  sumFinRat_mono _ _ (fun v => Rat.mul_le_mul_of_nonneg_left (h v) (unifLaw_isProb.1 v))

theorem avg_fixed {f : Amount S} (h : ∀ ω v, f (setCoord ω i v) = f ω) (x : World S) :
    avg i f x = f x := by
  simp only [avg,h,sumFinRat_mul_right,unifLaw_isProb.2,Rat.one_mul]

theorem avg_unit {f : Amount S} (i : Fin S) (h : ∀ x, unit (f x)) (x : World S) :
    unit (avg i f x) := by
  have ha := avg_mono (f:=fun _ => 0) (g:=f) (x:=x) (y:=x) i (fun v => (h _).1)
  have hb := avg_mono (f:=f) (g:=fun _ => 1) (x:=x) (y:=x) i (fun v => (h _).2)
  rw [avg_fixed (f:=fun _ => 0) (fun _ _ => rfl)] at ha
  rw [avg_fixed (f:=fun _ => 1) (fun _ _ => rfl)] at hb
  exact ⟨ha,hb⟩

theorem avg_good {o : Bool} {c : Scope S} {f : Amount S} (i : Fin S) (h : Level c o f) :
    Level c o (avg i f) := by
  refine ⟨?_,fun x y he => avg_mono i (fun v => h.rising _ _ (he.write i v)),avg_unit i h.range⟩
  intro x y he
  apply sumFinRat_congr
  intro v; rw [h.visible _ _ (he.write i v)]

theorem avg_invariant (i : Fin S) (f : Amount S) (x : World S) (v : Atom) :
    avg i f (setCoord x i v) = avg i f x := by simp only [avg,set_twice]

theorem avg_mul (i : Fin S) (f g : Amount S) (x : World S)
    (h : ∀ v, f (setCoord x i v) = f x) :
    avg i (fun ω => f ω * g ω) x = f x * avg i g x := by
  unfold avg; rw [←sumFinRat_mul_left]; apply sumFinRat_congr
  intro v; simp only [h]; grind

theorem avg_add (i : Fin S) (f g : Amount S) (x : World S) :
    avg i (fun ω => f ω + g ω) x = avg i f x + avg i g x := by
  unfold avg; rw [←sumFinRat_add]; apply sumFinRat_congr; intro v; grind

theorem avg_sub (i : Fin S) (f g : Amount S) (x : World S) :
    avg i (fun ω => f ω - g ω) x = avg i f x - avg i g x := by
  unfold avg; rw [←sumFinRat_sub]; apply sumFinRat_congr; intro v; grind

end Coordinated
