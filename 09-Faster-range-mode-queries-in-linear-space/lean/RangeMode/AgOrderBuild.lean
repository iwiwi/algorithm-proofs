module

public import RangeMode.AgRankCount

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

theorem digit_steps_bound (a : Band.Params) {n : Nat} (h : 0<n) :
    digitSteps n (orderDepth a)≤n*a.Z^2 := by
  have hh := Nat.le_mul_of_pos_left a.L h
  have hs := Nat.le_mul_of_pos_right n (Nat.lt_of_lt_of_le (by decide) (large a))
  have hp : 26*a.L≤a.Z^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans (by have := a.slack; have := a.big; omega) a.tiny) (LZ _)
  apply Nat.le_trans _ (Nat.mul_le_mul_left n hp)
  unfold digitSteps orderDepth
  rw [show 5*a.L*(2*n+(n+n))=20*(n*a.L) by
    rw [show 2*n+(n+n)=4*n by omega]; rw [show 20=5*4 from rfl]; ac_rfl,
    Nat.mul_left_comm n 26]
  omega

variable {I : Type} {e : Env I} {n m t z b u : I → Nat}
  {k : I → Tape} {a : I → Band.Params} {v : I → Mem}

theorem Scalars.orderDepth (p : Scalars e a) : Know e (fun i => AG.orderDepth (a i)) :=
  (p.lit 5 (by decide)).mul p.L (p.broad (fun i => by have := LZ (a i); have := ZN (a i); omega))

theorem Access.sort (p : Access e n k (fun _ => 0)) (s : Scalars e a)
    (hn : Know e n) (hp : ∀ i, 0<n i) (hs : ∀ i, n i≤(a i).N)
    (hk : ∀ i j, j<n i → k i j<(a i).N^5)
    (ht : ∀ i, n i*(a i).Z^2≤t i) (hm : ∀ i, m i≤t i)
    (hz : ∀ i, 4*n i+1+b i≤z i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Ordered g (fun i => a (f i)) (fun i => n (f i)) (fun i => k (f i)) →
      Writes g (fun i => m (f i)) (fun i => v (f i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e m v t z := by
  have hh := (sorted_write s.room hn s.orderDepth p (z:=fun i => 2*n i+1)
    (fun _ => Nat.le_refl _)).mono (u:=t) (fun i => Nat.le_trans (digit_steps_bound _ (hp i)) (ht i))
  unfold Produces at hh
  refine hh.usingTable (b:=b) ?_ ?_ ?_ hm ?_
  · intro i; rw [sorted_length]; have := hz i; omega
  · intro i; rw [sorted_length]; have := hz i; omega
  · intro i; rw [sorted_length]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (a i).zp)) (ht i)
  intro J g f hf hc
  exact run hf ⟨s.pull hf,hn.pull hf,fun _ => hs _,p.pull hf,fun _ => hk _,hc.list⟩

theorem Access.order (p : Access e n k u) (s : Scalars e a)
    (hn : Know e n) (hp : ∀ i, 0<n i) (hs : ∀ i, n i≤(a i).N)
    (hk : ∀ i j, j<n i → k i j<(a i).N^5)
    (ht : ∀ i, n i*(a i).Z^2≤t i) (hu : ∀ i, steps (n i) (u i)≤t i) (hm : ∀ i, m i≤t i)
    (hz : ∀ i, 6*n i+2+b i≤z i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Ordered g (fun i => a (f i)) (fun i => n (f i)) (fun i => k (f i)) →
      Writes g (fun i => m (f i)) (fun i => v (f i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e m v t z := by
  refine ((Writes.nat (s:=fun _ => 0) hn p).mono hu).usingTable
    (b:=fun i => 4*n i+1+b i) ?_ ?_ ?_ hm ?_
  · intro i; have := hz i; omega
  · intro i; have := hz i; omega
  · intro i; exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (a i).zp)) (ht i)
  intro J g f hf hc
  have ha : Access g (fun i => n (f i)) (fun i => k (f i)) (fun _ => 0) :=
    ⟨fun hu hx hi => (hc.pull hu).at hx hi⟩
  exact ha.sort (s.pull hf) hc.length (fun _ => hp _) (fun _ => hs _) (fun _ => hk _)
    (fun _ => ht _) (fun _ => hm _) (fun _ => Nat.le_refl _) (fun hu => run (hf.trans hu))

end RangeMode.AG
