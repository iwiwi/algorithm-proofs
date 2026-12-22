module

public import RangeMode.ClipKit

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Kit

def common (p : Kit) (l r : Lists) :=
  total p.groups (fun i => (l i).trueHits (r i))

structure Tests (p : Kit) (l r f : Lists) : Prop where
  left : p.heavy l
  right : p.heavy r
  third : p.light f
  unique : ∀ i < p.groups, (l i).trueHits (f i) ≤ (f i).n

theorem mean {p : Kit} {l r f : Lists} (h : p.Tests l r f) :
    total p.seeds (p.bill l r f) ≤
      p.seeds*(512*(146*(p.B*p.t)+p.t*p.common l r)) := by
  have he := total_le (n := p.groups) (fun i hi => Index.mean (z := p.z)
    (h.left.1 i hi) (h.right.1 i hi) (h.third.1 i hi) (h.unique i hi))
  apply Nat.le_of_mul_le_mul_left _ p.z.sp'
  unfold bill
  rw [total_flip,← total_scale]
  apply Nat.le_trans he
  rw [total_scale,total_scale,Nat.mul_left_comm p.z.scale p.seeds,
    Nat.mul_left_comm p.z.scale 512]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have hh : total p.groups (fun i => p.z.bound (l i) (r i) (f i)) =
      total p.groups (fun i => (l i).n)+total p.groups (fun i => (r i).n)+
        p.z.scale*(p.B*p.t+zeta p.d*total p.groups (fun i => (f i).n)+p.t*p.common l r) := by
    simp only [Index.bound,total_add,total_scale,total_const,common]
    change _+p.z.scale*(p.t*(p.groups*p.t)+_+_) = _
    rw [p.count,Nat.mul_comm p.t p.B]; rfl
  rw [hh,Nat.mul_add p.z.scale,Nat.mul_add p.z.scale,Nat.mul_add p.z.scale,
    Nat.mul_left_comm p.z.scale 146]
  have hl := h.left.2; have hr := h.right.2
  have ht := Nat.mul_le_mul_left p.z.scale h.third.2
  omega

structure Data (p : Kit) (l r f : Lists) (s : Nat) (a b v : Mem) : Prop where
  left : Agrees p.big a (p.table l)
  right : Agrees p.big b (p.table r)
  last : Agrees p.smallCap v (p.tape f s)
  seed : s < p.seeds

theorem works {p : Kit} {l r f : Lists} {s : Nat} {a b v : Mem} (h : p.Tests l r f)
    (hh : p.Data l r f s a b v) (g : Vec) :
    let y := p.run a b v s g
    p.t*y.time ≤ p.t*(128+2048*p.groups)+16384*p.bill l r f s ∧
    ∀ i < p.groups, ∀ k < (l i).n, (r i).has ((l i).token k) → (f i).has ((l i).token k) →
      g ((l i).key k) ≤ g y.val := by
  have hv : Agrees (p.smallSize f s) v (p.tape f s) :=
    fun _ hi => hh.last _ (Nat.lt_of_lt_of_le hi (tiny h.third s))
  have h₁ (i : Nat) (hi : i < p.groups) :
      p.t*(p.unitQuery a b v s g i).time ≤ 16384*p.z.quote (l i) (r i) (f i) s ∧
      ∀ k < (l i).n, (r i).has ((l i).token k) → (f i).has ((l i).token k) →
        g ((l i).key k) ≤ g (p.unitQuery a b v s g i).val := by
    have hv' := index_ok hv hi
    have he := Index.run_ok (z := p.z) (l := l i) (r := r i) (f := f i)
      (pack_at hh.left hi) (pack_at hh.right hi) hv'
      (h.left.1 i hi) (h.right.1 i hi) (h.third.1 i hi) hh.seed g
    exact he
  constructor
  · have he := total_le (fun i hi => (h₁ i hi).1)
    rw [total_scale,total_scale] at he
    change p.t*(128+2048*p.groups+total p.groups (fun i => (p.unitQuery a b v s g i).time)) ≤ _
    rw [Nat.mul_add]
    exact Nat.add_le_add_left he _
  intro i hi k hk ha hb
  exact Nat.le_trans ((h₁ i hi).2 _ hk ha hb) (race_ok g (p.unitQuery a b v s g) p.gp i hi)

end Kit

end RangeMode.Clip
