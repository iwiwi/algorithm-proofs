module

public import RangeMode.MeetRace

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Bundle

theorem bp (p : Bundle) : 0 < p.B := p.count ▸ Nat.mul_pos p.gp p.tp
theorem count_le (p : Bundle) : p.groups ≤ p.B := by
  rw [← p.count]; exact Nat.le_mul_of_pos_right _ p.tp

theorem seed_lt (p : Bundle) (x y : Lists) : p.seed x y < p.seeds :=
  (least_spec p.sp (p.charge x y)).1

theorem seed_ok {p : Bundle} {x y : Lists} (hx : p.good x) (hy : p.good y)
    (hb : p.budget x y) :
    p.charge x y (p.seed x y) ≤ 6912*p.B*p.t := by
  have hh := total_le (n := p.groups) (fun i hi => Atlas.mean (hx.1 i hi) (hy.1 i hi))
  apply Nat.le_of_mul_le_mul_left _ p.sp
  apply Nat.le_trans (least_spec p.sp (p.charge x y)).2
  unfold charge
  rw [total_flip]
  apply Nat.le_trans hh
  simp only [total_scale,total_add,total_const]
  apply Nat.mul_le_mul_left
  have hl := hx.2
  have hr := hy.2
  have ht := Nat.mul_le_mul_left p.t hb
  rw [Nat.mul_left_comm p.t 8,Nat.mul_comm p.t p.B] at ht
  rw [p.count,Nat.mul_comm p.t p.B,Nat.mul_assoc 6912]
  rw [Nat.mul_assoc 9] at hl hr
  omega

def size (p : Bundle) := p.groups*p.words
def record (p : Bundle) (x : Lists) : Mem := pack p.words (fun i => p.write (x i))
def one (p : Bundle) (a b : Mem) (s : Nat) (f : Vec) (i : Nat) :=
  p.query (view a (i*p.words)) (view b (i*p.words)) s f
def run (p : Bundle) (a b : Mem) (s : Nat) (f : Vec) :=
  race f (p.one a b s f) p.groups

theorem exact {p : Bundle} {x y : Lists} {a b : Mem}
    (hx : p.good x) (hy : p.good y)
    (ha : Agrees p.size a (p.record x)) (hb : Agrees p.size b (p.record y))
    (f : Vec) {i k : Nat} (hi : i < p.groups) (hk : k < (x i).n)
    (he : (y i).has ((x i).token k)) :
    f ((x i).key k) ≤ f (p.run a b (p.seed x y) f).val := by
  have hh := p.seed_lt x y
  have ht := (Atlas.query_ok (pack_at ha hi) (pack_at hb hi)
    (hx.1 i hi) (hy.1 i hi) hh f).2 k hk he
  exact Nat.le_trans ht (race_ok f (p.one a b (p.seed x y) f) p.gp i hi)

theorem time {p : Bundle} {x y : Lists} {a b : Mem}
    (hx : p.good x) (hy : p.good y) (hu : p.budget x y)
    (ha : Agrees p.size a (p.record x)) (hb : Agrees p.size b (p.record y)) (f : Vec) :
    (p.run a b (p.seed x y) f).time ≤ 120000000*p.B := by
  let h i hi := (Atlas.query_ok (pack_at ha hi) (pack_at hb hi)
    (hx.1 i hi) (hy.1 i hi) (p.seed_lt x y) f).1
  have hh := total_le h
  rw [total_scale,total_scale] at hh
  have ht : total p.groups (fun i => (p.one a b (p.seed x y) f i).time) ≤
      16384*(6912*p.B) := by
    apply Nat.le_of_mul_le_mul_left _ p.tp
    apply Nat.le_trans hh
    rw [Nat.mul_left_comm p.t,Nat.mul_comm p.t]
    exact Nat.mul_le_mul_left _ (seed_ok hx hy hu)
  have := p.count_le; have := p.bp
  simp only [run,race]
  omega

end Bundle

end RangeMode.Meet
