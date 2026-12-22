module

public import RangeMode.AgLeaders

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Positions (key ord)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {A : I → List Nat}
  {a : I → Band.Params} {x y j : I → Nat}

structure Dataset (e : Env I) (a : I → Band.Params) (A : I → List Nat) : Prop extends Timing e a where
  n : Know e (fun i => (A i).length)
  link : ∀ i, Fine.Linked Bulk.standard (A i).length (a i)
  book : ∀ i, Fine.Book (A i) (a i).B (a i).Q (e.m i)
  visible : ∀ i, 12*(A i).length≤e.seen i

theorem Front.dataset : Dataset base (fun i => i.a) (fun i => i.A) :=
  ⟨timing,prefixLength,fun i => i.link,fun i => i.book,
    fun i => Nat.mul_le_mul_right i.n (by decide : 12≤128)⟩

theorem Dataset.pull (p : Dataset e a A) (hf : Refines e g f) :
    Dataset g (fun i => a (f i)) (fun i => A (f i)) :=
  ⟨p.toTiming.pull hf,p.n.pull hf,fun _ => p.link _,
    fun i => Fine.retain (p.link _).clock.toShape (p.book _)
      ((hf.mem i).weaken (p.visible _)),
    fun i => Nat.le_trans (p.visible _) (hf.seen i)⟩

theorem Dataset.fits (p : Dataset e a A) (h : ∀ i, x i<12*(A i).length) : Word e x :=
  p.room.atWord (fun i => Nat.lt_of_lt_of_le (h i) (p.visible i))

theorem Dataset.load (p : Dataset e a A) (hx : Know e x) (h : ∀ i, x i<12*(A i).length) :
    Know e (fun i => e.m i (x i)) := p.room.load hx (fun i => Nat.lt_of_lt_of_le (h i) (p.visible i))

theorem Dataset.read (p : Dataset e a A) {k : Nat} (hk : k≤10)
    (hj : Know e j) (hi : ∀ i, j i<(A i).length) :
    Know e (fun i => e.m i (k*(A i).length+j i)) := by
  have hb (i) := Nat.mul_le_mul_right (A i).length hk
  have hh (i) : k*(A i).length+j i<12*(A i).length := by have := hb i; have := hi i; omega
  exact p.load ((p.n.constantMul k (p.fits fun i =>
    Nat.lt_of_le_of_lt (Nat.le_add_right ..) (hh i))).add hj (p.fits hh)) hh

theorem Dataset.key (p : Dataset e a A) (hj : Know e j) (hi : ∀ i, j i<(A i).length) :
    Know e (fun i => Positions.key (A i) (j i)) :=
  (p.load hj (by intro i; have := hi i; omega)).congr
    (fun i => (p.book i).pos.item _ (hi i))

theorem Dataset.ordinal (p : Dataset e a A) (hj : Know e j) (hi : ∀ i, j i<(A i).length) :
    Know e (fun i => ord (A i) (j i)) :=
  (p.read (by decide : 3≤10) hj hi).congr (fun i => (p.book i).pos.idx _ (hi i))

theorem Dataset.first (p : Dataset e a A) (hj : Know e j) (hi : ∀ i, j i<(A i).length) :
    Know e (fun i => Positions.base (A i) (Positions.key (A i) (j i))) := by
  apply (p.read (by decide : 1≤10) hj hi).congr
  intro i; rw [Nat.one_mul]; exact (p.book i).pos.start _ (hi i)

theorem Dataset.count (p : Dataset e a A) (hj : Know e j) (hi : ∀ i, j i<(A i).length) :
    Know e (fun i => (A i).count (Positions.key (A i) (j i))) := by
  have hb (i) : Positions.base (A i) (Positions.key (A i) (j i))<(A i).length := by
    have := Positions.fits (A i) (Positions.key (A i) (j i))
    have := Positions.ord_lt (hi i); omega
  apply (p.read (by decide : 2≤10) (p.first hj hi) hb).congr
  intro i
  rw [←(p.book i).pos.start _ (hi i)]
  exact (p.book i).pos.size _ (hi i)

theorem Dataset.last (p : Dataset e a A) (hj : Know e j) (hi : ∀ i, j i<(A i).length) :
    Flag e (fun i => isLast (A i) (j i)) := by
  apply Flag.eq p.room _ (p.count hj hi)
  apply (p.ordinal hj hi).add p.room.one
  apply p.nat
  intro i
  exact Nat.le_trans (Positions.ord_lt (hi i))
    (Nat.le_trans List.count_le_length (Nat.le_of_lt (link_small (p.link i))))

end RangeMode.AG
