module

public import RangeMode.AgLocalRanks

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {d : Nat} {n j : I → Nat} {v : I → Tape}

theorem LocalStep (a : Band.Params) {d u : Nat} (hu : u≤a.Z) :
    steps u (a.Z^d)≤a.Z^(d+2) :=
  Nat.le_trans (step_by a (Nat.le_trans hu (oneZ _)) (Nat.le_refl (a.Z^d))) (a.power (by omega))

theorem Access.localRank (h : Access e n v (fun i => (a i).Z^d)) (u : Scalars e a)
    (hn : Know e n) (hl : ∀ i, n i≤(a i).Z) (hv : ∀ i k, k<n i → v i k<(a i).N)
    (hj : Know e j) (hi : ∀ i, j i<n i) :
    Eval e (fun i => Dense.rank (n i) (asSigned (v i)) (j i)) (fun i => (a i).Z^(d+2)) := by
  refine ((countBits (b:=fun i => precedes (v i) (j i)) (t:=fun i => (a i).Z^d)
    u.room hn (u.nat (fun i => Nat.le_trans (hl i) (ZN _))) ?_).congr
    (fun i => rank_count (b:=(a i).L) (hv i) (hi i))).mono (fun i => LocalStep _ (hl i))
  intro J g f k hf hk ht
  have ha := h.get hf hk ht
  have hb := h.get hf (hj.pull hf) (fun _ => hi _)
  have he := u.room.pull hf
  exact (Test.lt he ha hb).or ((Test.eq he ha hb).and ((Flag.lt he hk (hj.pull hf)).atTime _))

theorem Access.localAt (h : Access e n v (fun i => (a i).Z^d)) (u : Scalars e a)
    (hn : Know e n) (hl : ∀ i, n i≤(a i).Z) (hv : ∀ i k, k<n i → v i k<(a i).N)
    (hj : Know e j) (hi : ∀ i, j i<n i) :
    Eval e (fun i => Dense.atRank (n i) (asSigned (v i)) (j i)) (fun i => (a i).Z^(d+2+2)) := by
  have ht : Access e n (fun i k => bit (decide (Dense.rank (n i) (asSigned (v i)) k=j i)))
      (fun i => (a i).Z^(d+2)) := by
    constructor
    intro J g f k hf hk hx
    have hu := u.pull hf
    exact (Test.eq hu.room ((h.pull hf).localRank hu (hn.pull hf) (fun _ => hl _)
      (fun _ => hv _) hk hx) ((hj.pull hf).eval _)).bit
  exact ((ht.argmax u.room hn (fun _ => Nat.zero_lt_of_lt (hi _))).congr
    (fun i => rank_inverse _ (hi i))).mono (fun i => LocalStep _ (hl i))

end RangeMode.AG
