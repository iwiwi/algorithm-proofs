module

public import RangeMode.AgPicks

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)

def comparison (p : Pool) (x y k j : Nat) :=
  (!decide (p.picked x j < p.P)) ||
    decide (p.v x (p.ref j (p.picked x j)) k < p.v x y k)

theorem live_iff (p : Pool) (x y k n : Nat) :
    every n (comparison p x y k)=p.step n x y k := by
  apply Bool.eq_iff_iff.mpr
  simp only [every_iff,comparison,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,p.keep_iff]
  constructor
  · intro h j hj hp; exact (h j hj).resolve_left (fun hn => hn hp)
  intro h j hj; by_cases hp : p.picked x j < p.P
  · exact Or.inr (h j hj hp)
  exact Or.inl hp

theorem bias_lt {a : Band.Params} {v w : Int} (hv : narrow a v) (hw : narrow a w) :
    (bias a v<bias a w) ↔ v<w := by
  rw [← Nat.not_le,bias_le hw hv]; omega

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Pool} {j x y k n : I → Nat}

structure PoolValues (e : Env I) (a : I → Band.Params) (p : I → Pool) : Prop
    extends PoolShape e a p where
  dsize : Know e (fun i => (p i).d)
  depth : ∀ i, (p i).d≤(a i).d
  valid : ∀ i x y k, x<(p i).G → y<(p i).G → narrow (a i) ((p i).v x y k)
  value : ∀ {J : Type} {g : Env J} {f : J → I} {x y k : J → Nat},
    Refines e g f → Know g x → (∀ i, x i<(p (f i)).G) →
    Know g y → (∀ i, y i<(p (f i)).G) → Know g k →
    Eval g (fun i => bias (a (f i)) ((p (f i)).v (x i) (y i) (k i)))
      (fun i => (a (f i)).Z)

theorem PoolValues.pull (h : PoolValues e a p) (hf : Refines e g f) :
    PoolValues g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toPoolShape.pull hf,h.dsize.pull hf,fun _ => h.depth _,fun _ => h.valid _,
    fun hu => h.value (hf.trans hu)⟩

theorem PoolValues.compare (h : PoolValues e a p) (u : Picks e a p n)
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) (hy : Know e y) (hl : ∀ i, y i<(p i).G)
    (hk : Know e k) (hj : Know e j) (hj' : ∀ i, j i<n i) :
    Test e (fun i => comparison (p i) (x i) (y i) (k i) (j i)) (fun i => (a i).Z) := by
  have hb := Flag.lt h.room (u.slot hj hj' hx hi) h.capacity
  have hv := h.value (Refines.refl e) hx hi (u.selected hj hj' hx hi)
    (fun _ => Pool.ref_lt ..) hk
  have hw := h.value (Refines.refl e) hx hi hy hl hk
  apply (((hb.neg h.room).atTime _).or (Test.lt h.room hv hw)).congr
  intro i
  simp only [comparison,id,bias_lt (h.valid i _ _ _ (hi i) (Pool.ref_lt ..))
    (h.valid i _ _ _ (hi i) (hl i))]

theorem PoolValues.live (h : PoolValues e a p) (u : Picks e a p n) (hn : ∀ i, n i≤(a i).w)
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) (hy : Know e y) (hl : ∀ i, y i<(p i).G)
    (hk : Know e k) :
    Test e (fun i => (p i).step (n i) (x i) (y i) (k i)) (fun i => (a i).Z^6) := by
  refine ((Test.every (b:=fun i => comparison (p i) (x i) (y i) (k i)) (t:=fun i => (a i).Z)
    h.room u.history.rows ?_).congr (fun _ => live_iff ..)).mono ?_
  · intro J g f j hf hj hj'
    exact (h.pull hf).compare (u.pull hf) (hx.pull hf) (fun _ => hi _) (hy.pull hf)
      (fun _ => hl _) (hk.pull hf) hj hj'
  intro i
  have ha : n i≤(a i).Z^1 := by rw [Nat.pow_one]; exact Nat.le_trans (hn i) (w_Z _)
  exact Nat.le_trans (step_by _ ha (Nat.le_of_eq (Nat.pow_one _).symm)) ((a i).power (by decide))

end RangeMode.AG
