module
public import Reach.DepthPlacement

@[expose] public section

/-! The computed sibling keys and a local placement condition imply all pairwise noncrossing inequalities, hence Euler equality. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {k : Rank} {sides : Back A E → Bool}
namespace Tour
variable (t : Tour A E r k)
include t

theorem high_pair (p : allowed (plain E)) (d : Ranked t.g r k)
    (m : Placed A E r k t.g.layout.signs)
    (u : inRoot r e) (v : inRoot r f) (z : e ≠ f) (l : height f ≤ height e) :
    apart k e f := by
  obtain ⟨x,i,a,_⟩ := t.g.stem e
  by_cases n : between (tip k e) (plug k e) (tip k f) ∨
      between (tip k e) (plug k e) (plug k f)
  · have h := (t.g.parent_edge i).2.1
    change height e < pre A x at h
    have y := Nat.lt_of_le_of_lt l h
    have b := m.near u v ⟨i,a⟩ l n
    have c := fun q => t.comes p d u v q a b h y
    have w := fun q => t.comes p d v u q b a y h
    rcases Nat.lt_or_eq_of_le l with j|j
    · have k₁ := t.cross_strict m u v j c w
      have k₂ := (t.exterior u v a b h j).2
      unfold apart between at *; omega
    have eq := t.g.distinct (t.g.returns e).first (t.g.returns f).first j.symm
    have b₁ : stemOf f x := ⟨by rw [←eq]; exact i,b⟩
    rcases Nat.lt_or_gt_of_ne (mt (t.tip_inj u v) z) with t₁|t₂
    · exact t.cross_at_tie m u v ⟨i,a⟩ b₁ eq t₁ (c t₁)
    exact (t.apart_rev u v z).mpr (t.cross_at_tie m v u b₁ ⟨i,a⟩ eq.symm t₂ (w t₂))
  exact iff_of_false (fun h => n (.inl h)) (fun h => n (.inr h))

theorem clear (p : allowed (plain E)) (d : Ranked t.g r k)
    (m : Placed A E r k t.g.layout.signs) : Clears A E r k := by
  intro e f u v h
  rcases Nat.le_total (height f) (height e) with l|l
  · exact t.high_pair p d m u v h l
  exact (t.apart_rev u v h).mpr (t.high_pair p d m v u (Ne.symm h) l)

end Tour

end Reach.DF
