module
public import Reach.DepthSibling

@[expose] public section

/-! If the return of greater height ends strictly above a common fork, it lies to the left precisely when its tip precedes the other tip. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {k : Rank} {sides : Back A E → Bool}
namespace Tour
variable (t : Tour A E r k)
include t

theorem clip {p q u₀ : Nat} (c : anc A y x) (w : y≠x)
    (i : localG A E r z v) (j : localG A E r p q) (a : anc A x z) (b : anc A x p)
    (d : localG A E r y u₀) :
    (k y u₀ < k z v ∧ k y u₀ < k p q) ∨ (k z v < k y u₀ ∧ k p q < k y u₀) := by
  obtain ⟨l,h,n⟩ := t.g.first c w
  have c₁ := (t.segment h d.1 i).mp (t.g.trans n a)
  have c₂ := (t.segment h d.1 j).mp (t.g.trans n b)
  have out : ¬anc A l y := fun l => h.2.2 (t.g.antisymm (t.g.parent_edge h).1 l)
  have z := mt (t.segment h d.1 d).mpr out
  omega

theorem head_up (d : anc A x (tail e)) (w : height e < pre A x) :
    anc A (head e) x ∧ head e ≠ x :=
  ⟨t.g.chain (t.g.returns e) d (Nat.le_of_lt w),fun p => Nat.ne_of_lt w (congrArg (pre A) p)⟩

theorem exterior (p : inRoot r e) (q : inRoot r f)
    (a : anc A x (tail e)) (b : anc A x (tail f)) (u : height e < pre A x)
    (v : height f < height e) :
    ((plug k e < tip k e ∧ plug k e < tip k f) ∨ (tip k e < plug k e ∧ tip k f < plug k e)) ∧
    ((plug k f < tip k e ∧ plug k f < plug k e) ∨ (tip k e < plug k f ∧ plug k e < plug k f)) := by
  obtain ⟨c,h⟩ := t.head_up a u
  have g := (t.head_up b (Nat.lt_trans v u)).1
  have d := t.g.chain g c (Nat.le_of_lt v)
  have n : head f ≠ head e := fun t => Nat.ne_of_lt v (congrArg (pre A) t)
  exact ⟨t.clip c h (t.edge p) (t.edge q) a b (t.inv p),
    t.clip d n (t.edge p) (t.inv p) (t.g.returns e)
      (t.g.refl (t.g.returns e).first) (t.inv q)⟩

theorem compare_signs (z : Clears A E r k) (p : inRoot r e) (q : inRoot r f)
    (a : anc A x (tail e)) (b : anc A x (tail f)) (u : height e < pre A x)
    (v : height f < height e) :
    direction k e = true ↔ tip k e < tip k f := by
  have n : e ≠ f := fun h => Nat.ne_of_lt v (congrArg height h.symm)
  have h := z p q n
  have i := t.exterior p q a b u v
  have w := mt (t.tip_inj p q) n
  unfold apart between at h
  simp only [direction,decide_eq_true_eq]
  omega

end Tour

end Reach.DF
