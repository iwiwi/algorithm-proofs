module

public import Sorting.Pooling.GroupCost

@[expose] public section

/-!
# Executing all comparisons to a pivot followed by the adaptive fine search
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

theorem post (he : c.fine b k t e) {i : I} (hi : i ∈ (c.act b k t).sent) :
    Fits a.r.γ a.r.ρ ((c.act b k t).f i) ((c.act b k t).z i) := by
  obtain ⟨hi,hh⟩ := mem_filter.mp (show i ∈ c.o.winsAt c.y b k from hi)
  obtain ⟨q,hq,hn,hf⟩ := c.o.valid _ _ hh
  rw [c.other hi]
  change Fits _ _ (c.o.tag (b i) k) _
  rw [hf]
  exact keep a.hj c.valid (c.has i hi).2 (c.across i hi) he.inside hq (renewed c.high he hn) _

theorem sound {ω : Ω} (ho : Proper B g ω x.z) (ht : t.Has (g p ω))
    (hb : ∀ i ∈ c.y, Jitter.side (b i) (g i ω) (g p ω)) (he : c.fine b k t e)
    (i : I) (hi : i ∈ c.y ∪ {p}) : Good B g ω (c.act b k t).z i := by
  rcases mem_union.mp hi with hi|hi
  · unfold Good
    rw [c.other hi]
    exact ⟨(c.across i hi).ready he.inside _,
      (c.across i hi).has he.inside (ho i).2 ht (hb i hi)⟩
  obtain rfl := mem_singleton.mp hi
  unfold Good
  rw [show (c.act b k t).z i = t from ite_eq_left rfl]
  exact ⟨(ready_fine c.wide c.low he).1,ht⟩

include c in
theorem play (ho : Oracle f P g) (hs : ∀ ω, P ω → Proper B g ω x.z)
    (hv : p ∈ v) (hp : (x.z p).lo = 0) (hz : ∀ ω, P ω → z.Has (g p ω))
    (hd : (d:ℝ)+lg z.len-lg (x.z p).hi ≤ 2*(a.r.b*a.r.G^10)) :
    Game f P (fun ω o e => a.process.Outcome x g u v w ω o (d+e)) := by
  apply (Jitter.compare_all ho c.dis).bind
  intro b l
  have ht := tiltable c.size b c.o c.across c.high
  apply (Jitter.fine_search ht a.r.bins ((ho.cut p).restrict (fun _ h => h.1))
    (fun ω h => hz ω h.1)).ret (fun y _ => c.act b y.1 y.2)
  intro ω hω y e hy
  have he : c.fine b y.1 y.2 e := hy.2
  rw [hω.2.1]
  refine ⟨c.sub,singleton_subset_iff.mpr hv,?_,Nat.cast_le.mpr c.size.le,filter_subset _ _,
    c.sound (hs ω hω.1) hy.1 hω.2.2 he,fun i hi => c.post he hi,?_⟩
  · change 0 < c.y.card + ({p} : Finset I).card
    simp
  · change _ + a.r.X*(({p} : Finset I).card:ℝ) ≤ _
    rw [card_singleton,Nat.cast_one,mul_one]
    exact c.cost hp hd he

end Group
end Pass

end
end Sorting.Pooling.Gear
