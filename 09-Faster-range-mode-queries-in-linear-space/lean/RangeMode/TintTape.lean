module

public import RangeMode.TintJob

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

def line (p : Kit) (f : Lists) (s : Vec) (i : Nat) := p.z.short (f i) (s i)
def used (p : Kit) (f : Lists) (s : Vec) := storage p.groups (line p f s)
def tape (p : Kit) (f : Lists) (s : Vec) :=
  assemble p.groups (line p f s) fun i => p.z.compact (f i) (s i)

theorem tiny {p : Kit} {f : Lists} (h : p.light f) (s : Vec) :
    used p f s ≤ p.smallCap := by
  have ht := total_le (n := p.groups) (fun i hi => Index.memory (z := p.z) (h.1 i hi) (s i))
  change total p.groups (fun i => line p f s i*p.t) ≤
    total p.groups (fun i => 16*(2^(2*p.d)*(p.t*p.t+(f i).n))) at ht
  simp only [total_scale,total_add,total_const,p.count,Nat.mul_comm p.t p.B] at ht
  apply Nat.le_of_mul_le_mul_right _ p.tp
  have hx : total p.groups (line p f s)*p.t ≤ 32*(2^(2*p.d)*(p.B*p.t)) := by
    rw [Nat.mul_comm,← total_scale]
    have hv : total p.groups (fun i => p.t*line p f s i) =
        total p.groups (fun i => line p f s i*p.t) := total_congr (fun _ _ => Nat.mul_comm ..)
    rw [hv]
    apply Nat.le_trans ht
    have he := Nat.mul_le_mul_left (2^(2*p.d)) (Kit.flen h)
    rw [Nat.mul_add]; omega
  have hh := Nat.le_trans (Nat.mul_le_mul_right p.t p.count_le)
    (Nat.le_mul_of_pos_left (p.B*p.t) (Nat.pow_pos (by decide : 0 < 2) (n := 2*p.d)))
  rw [used,storage,Nat.add_mul,Kit.smallCap,Nat.mul_assoc,Nat.mul_assoc]; omega


def single (p : Kit) (a b v : Mem) (s : Vec) (g : Vec) (i : Nat) :=
  p.unitQuery a b v (s i) g i
def query (p : Kit) (a b v : Mem) (s : Vec) (g : Vec) :=
  race g (single p a b v s g) p.groups

structure Data (x : Job) (p : Kit) (s : Vec) (a b v : Mem) : Prop where
  left : Agrees p.big a (p.first x.S x.X)
  right : Agrees p.big b (p.first x.T x.Y)
  last : Agrees p.smallCap v (tape p (x.f p) s)

theorem one {x : Job} {p : Kit} {s : Vec} {a b v : Mem}
    (h : x.good p) (hs : Works x p s) (hm : Data x p s a b v)
    (g : Vec) (i : Nat) (hi : i < p.groups) :
    p.t*(single p a b v s g i).time ≤ 16384*x.localCost p i (s i) ∧
    ∀ k < (x.l p i).n, (x.r p i).has ((x.l p i).token k) → (x.f p i).has ((x.l p i).token k) →
      g ((x.l p i).key k) ≤ g (single p a b v s g i).val := by
  have ht := Kit.tests h.1 h.2.1 h.2.2.1 x.X x.Y
  have hv : Agrees (used p (x.f p) s) v (tape p (x.f p) s) :=
    fun _ hj => hm.last _ (Nat.lt_of_lt_of_le hj (tiny ht.third s))
  have hv' := index_ok hv hi
  have hl := hm.left
  have hr := hm.right
  unfold Kit.big Kit.first Kit.table at hl hr
  have ha := pack_at hl hi
  have hb := pack_at hr hi
  exact Index.run_ok (z := p.z) (l := x.l p i) (r := x.r p i) (f := x.f p i)
    ha hb hv'
    (ht.left.1 i hi) (ht.right.1 i hi) (ht.third.1 i hi) (hs.1 _ hi) g

end RangeMode.Tint
