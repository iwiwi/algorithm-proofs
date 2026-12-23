module

public import Convolution.Wide.Arrays

@[expose] public section
set_option autoImplicit false

namespace MSSC.Wide
variable {A I J : Type} [Model A] {n k d b : I → Nat} {x : I → A}

/-- In the first regime one quadratic operation per input value fits
in the budget for one call to the original algorithm on short keys. -/
structure Room (n d k : I → Nat) : Prop where
  dim : Poly n d
  small : Small n k
  pos : ∀ i, 0 < k i
  pay : Within n (fun i => 2^d i * k i^2) (fun i => peakRate (d i))

theorem Room.pull (u : Room n d k) (f : J → I) :
    Room (fun j => n (f j)) (fun j => d (f j)) (fun j => k (f j)) :=
  ⟨u.dim.reindex f,u.small.reindex f,fun _ => u.pos _,u.pay.reindex f⟩

theorem Room.fits (u : Room n d k) : Within n (fun i => k i^2) (fun i => peakRate (d i)) :=
  u.pay.mono fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem Room.once (u : Room n d k) :
    Within n (fun i => peakRate (d i)) (fun i => k i * peakRate (d i)) :=
  .by_le fun i => Nat.le_mul_of_pos_left _ (u.pos i)

/-- One long linear scan fits together with trial division of the
candidate primes. These are independent parts of the budget. -/
structure Shelf (n d k : I → Nat) : Prop where
  dim : Poly n d
  small : Small n k
  pos : ∀ i, 0 < k i
  pay : Within n (fun i => 2^d i * k i) (fun i => peakRate (d i))
  fits : Within n (fun i => k i^2) (fun i => peakRate (d i))

theorem Shelf.pull (u : Shelf n d k) (f : J → I) :
    Shelf (fun j => n (f j)) (fun j => d (f j)) (fun j => k (f j)) :=
  ⟨u.dim.reindex f,u.small.reindex f,fun _ => u.pos _,u.pay.reindex f,u.fits.reindex f⟩

theorem Shelf.once (u : Shelf n d k) :
    Within n (fun i => peakRate (d i)) (fun i => k i * peakRate (d i)) :=
  .by_le fun i => Nat.le_mul_of_pos_left _ (u.pos i)

theorem Room.shelf (u : Room n d k) : Shelf n d k :=
  ⟨u.dim,u.small,u.pos,lower_bill u.pay,u.fits⟩

theorem Room.full (_u : Room n d k) :
    Within n (fun i => k i * peakRate (d i)) (fun i => k i ^ 2 * peakRate (d i)) :=
  .by_le fun _ => Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem Room.total (_u : Room n d k) :
    Within n (fun i => k i * (k i * peakRate (d i))) (fun i => k i ^ 2 * peakRate (d i)) :=
  .by_le fun _ => by rw [← Nat.mul_assoc, Nat.pow_two]; exact Nat.le_refl _

def known_top (hb : Known n x b) : Known n x (fun i => top (b i)) :=
  let z := (hb.add (.nat _ 2)).bitSize
  ((z.add ((Param.const _ 2).mul z.known.bitSize)).add (.const _ 10)).pow2

theorem top_bill (hs : Small n b) (hw : Within n b k) :
    Within n (fun i => top (b i)) k :=
  ((hw.add ((Poly.const 2).within k)).factor
    ((Poly.const 65536).mul (((hs.add (.const 2)).bits_nat).pow 2))).mono fun _ => top_bound _

theorem reduced_bound {q : Query} {L c : Nat} (hp : 0 < L) (hc : c ≤ L) :
    (reduced q L c).bounded := by
  have h (f : Table) (r : Nat) (hr : r ≤ L) (a : Mask) :
      (residues q.n L r f a).natAbs ≤ 2^(bits L+1) := by
    have t : 0 < (L:Int) := by omega
    have := Int.emod_lt_of_pos (f a) t
    have := Int.emod_nonneg (f a) (Int.ne_of_gt t)
    have := bits_pow_bound L
    rw [Nat.pow_succ,residues,support]
    split <;> omega
  exact fun a => ⟨h _ _ (Nat.zero_le _) a,h _ _ (Nat.zero_le _) a,h _ _ hc a⟩

end MSSC.Wide
