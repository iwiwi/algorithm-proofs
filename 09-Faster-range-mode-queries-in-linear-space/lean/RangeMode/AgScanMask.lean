module

public import RangeMode.AgIndexedGrid

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

structure Scans {I : Type} (e : Env I) (a : I → Band.Params) (n : I → Nat) (S : I → Deep.Mask)
    (d : Nat) : Prop where
  test : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat},
    Refines e g f → Know g k → (∀ i, k i<n (f i)) →
    Test g (fun i => S (f i) (k i)) (fun i => (a (f i)).Z^d)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {n x j : I → Nat} {S : I → Deep.Mask} {d : Nat}

theorem Scans.pull (h : Scans e a n S d) (hf : Refines e g f) :
    Scans g (fun i => a (f i)) (fun i => n (f i)) (fun i => S (f i)) d :=
  ⟨fun hu => h.test (hf.trans hu)⟩

theorem Scans.count (h : Scans e a n S d) (p : Scalars e a) (hn : ∀ i, n i≤(a i).Z)
    (hx : Know e x) (hi : ∀ i, x i≤n i) :
    Eval e (fun i => Deep.weight (x i) (S i)) (fun i => (a i).Z^(1+(d+1))) :=
  (countBits (b:=S) (t:=fun i => (a i).Z^d) p.room hx
    (p.nat (fun i => Nat.le_trans (hi i) (Nat.le_trans (hn _) (ZN _))))
    (fun hf hk hl => h.test hf hk (fun i => Nat.lt_of_lt_of_le (hl i) (hi _)))).mono
    (fun i => step_by _ (Nat.le_trans (hi i) (Nat.le_trans (hn i) (Nat.le_of_eq
      (Nat.pow_one _).symm))) (Nat.le_refl _))

theorem Scans.whereAt (h : Scans e a n S d) (p : Scalars e a) (hn : ∀ i, n i≤(a i).Z)
    (hu : Know e n) (hp : ∀ i, 0<n i) (hj : Know e j) :
    Eval e (fun i => Deep.whereAt (n i) (S i) (j i))
      (fun i => (a i).Z^(1+(1+(d+1)+1))) := by
  have hv : Access e n (fun i k => bit (S i k && decide (Deep.weight k (S i)=j i)))
      (fun i => (a i).Z^(1+(d+1))) := by
    constructor
    intro J g f k hf hk hi
    have hc := (h.pull hf).count (p.pull hf) (fun _ => hn _) hk (fun i => Nat.le_of_lt (hi i))
    have hb := (h.test hf hk hi).mono (n:=fun i => (a (f i)).Z^(1+(d+1)))
      (fun i => (a (f i)).power (by omega))
    exact (hb.and (Test.eq (p.room.pull hf) hc ((hj.pull hf).eval _))).bit
  exact (hv.argmax p.room hu hp).mono
    (fun i => step_by _ (Nat.le_trans (hn i) (Nat.le_of_eq (Nat.pow_one _).symm)) (Nat.le_refl _))

theorem Scans.nth (h : Scans e a n S d) (p : Scalars e a) (hn : ∀ i, n i≤(a i).Z)
    (hu : Know e n) (hp : ∀ i, 0<n i) (hj : Know e j) :
    Eval e (fun i => Subset.nth (n i) (S i) (j i))
      (fun i => (a i).Z^(1+(1+(d+1)+1))) := by
  have hc := h.count p hn hu (fun _ => Nat.le_refl _)
  apply ((Test.lt p.room (hj.eval _) (hc.mono (fun _ => (a _).power (by omega)))).ite
    (h.whereAt p hn hu hp hj) (hu.eval _)).congr
  intro i; simp [Subset.nth]

end RangeMode.AG
