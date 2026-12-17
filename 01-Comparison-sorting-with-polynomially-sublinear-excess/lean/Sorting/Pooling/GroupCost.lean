module

public import Sorting.Pooling.Group

@[expose] public section

/-!
# Counting the ordinary comparisons and both pivot searches on a long path
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open scoped Classical
open Fold
namespace Pass
variable {B h Z M σ : ℝ} {j : ℕ} {I Ω Q : Type} [DecidableEq I] {a : Pass B h Z M σ j}
  {x : Lot I (Label h j)} {u v : Finset I} {w : Label h (j+1) → ℝ}
  {g : I → Ω → ℝ} {P : Ω → Prop} {f : Ω → Q → Bool}
  {z : Span} {d : ℕ} {p : I}

namespace Group
variable (c : a.Group x u p w z) {t : Span} {k e : ℕ} {b : I → Bool}

def act (b : I → Bool) (k : ℕ) (t : Span) : Act I (Label h (j+1)) where
  u := c.y
  v := {p}
  z i := if i = p then t else cut x.z b t i
  sent := c.o.winsAt c.y b k
  f i := c.o.tag (b i) k

def fine (b : I → Bool) (k : ℕ) (t : Span) (e : ℕ) :=
  Jitter.Fine z a.r.K a.r.A (totalPrice a.r c.y) (slopes c.y x.z b) (c.o.avg c.y b) k t e

theorem other {i : I} (hi : i ∈ c.y) (b : I → Bool) (k : ℕ) (t : Span) :
    (c.act b k t).z i = cut x.z b t i :=
  ite_eq_right (fun (he : i = p) => c.dis (he ▸ hi))

theorem charge (b : I → Bool) (k : ℕ) (t : Span) :
    bill B x.z (c.act b k t).z (c.y ∪ {p}) =
      bill B x.z (cut x.z b t) c.y + (t.fee B theta - (x.z p).fee B theta) := by
  rw [bill,sum_union (disjoint_singleton_right.mpr c.dis),sum_singleton]
  have he : (c.act b k t).z p = t := ite_eq_left rfl
  rw [he,bill]
  exact congrArg (· + (t.fee B theta - (x.z p).fee B theta))
    (sum_congr rfl (fun i hi => by rw [c.other hi]))

theorem cost (hp : (x.z p).lo = 0)
    (hd : (d:ℝ)+lg z.len-lg (x.z p).hi ≤ 2*(a.r.b*a.r.G^10)) (he : c.fine b k t e) :
    ((d+(c.y.card+e):ℕ):ℝ)+bill B x.z (c.act b k t).z (c.y ∪ {p})+a.r.X ≤
      B/10000*c.y.card+a.r.price*((∑ i ∈ c.o.winsAt c.y b k, w (c.o.tag (b i) k))-
        (∑ i ∈ c.y, value w (a.s.route a.r.n j (x.f i)))) := by
  have hh := compensate c.size c.o c.across c.high he
  have ht := (ready_fine c.wide c.low he).2
  have hl := a.r.long
  rw [← c.size] at hl
  have hv := sum_congr (s₁ := c.y) (s₂ := c.y) rfl
    (fun i hi => congrArg (fun p => value w (a.s.route a.r.n j p)) (c.has i hi).1)
  rw [Nat.cast_add,Nat.cast_add,c.charge,hv,sum_const,nsmul_eq_mul]
  linarith only [hh,ht,hl,lg_fee hp a.r.bp,hd]

end Group
end Pass

end
end Sorting.Pooling.Gear
