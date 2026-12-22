module

public import RangeMode.RunRect

@[expose] public section

namespace RangeMode.Run
open Probe

theorem sum_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [List.range_succ,ih,total]

theorem volume_append (l r : List Interval) : volume (l++r) = volume l + volume r := by
  simp [volume]

theorem volume_flat (xs : List Nat) (f : Nat → List Interval) :
    volume (xs.flatMap f) = (xs.map (fun i => volume (f i))).sum := by
  induction xs with
  | nil => simp [volume]
  | cons x xs ih => rw [List.flatMap_cons,volume_append,ih,List.map_cons,List.sum_cons]

namespace Grid

def level (g : Grid) (p q : Nat) :=
  (List.range p).flatMap (fun i => (List.range q).map (g.interval i))

theorem volume_eq (g : Grid) (p q : Nat) :
    volume (g.level p q) = total p (fun i => total q (fun j => (g.interval i j).len)) := by
  rw [level,volume_flat,sum_range]
  apply total_congr; intro i _
  rw [volume,List.map_map,sum_range]; rfl

theorem length_bound {g : Grid} {U V R : Nat} (h : Smooth g U V R) (p q : Nat) :
    volume (g.level p q) ≤ q*U + p*V + q*R + p*R + p*q := by
  have ha : total p (fun i => total q (fun _ => g.I.delta g.X i)) ≤ q*U := by
    rw [total_flip]
    exact total_bound (fun _ _ => g.I.cost h.left p)
  have hb : total p (fun _ => total q (g.J.delta g.Y)) ≤ p*V :=
    total_bound (fun _ _ => g.J.cost h.right q)
  have hc : total p (fun i => total q (g.dx i)) ≤ q*R := by
    rw [total_flip]
    exact total_bound (fun j _ => g.I.cost (h.down (g.J.last j)) p)
  have hd : total p (fun i => total q (g.dy i)) ≤ p*R :=
    total_bound (fun i _ => g.J.cost (h.across (g.I.first i)) q)
  rw [volume_eq]
  simp only [length h,total_add]
  rw [total_const p (total q (fun _ => 1)),total_const q 1,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd) _

theorem grid_bound {g : Grid} {U V R p q r : Nat} (h : Smooth g U V R)
    (hp : p ≤ r) (hq : q ≤ r) :
    volume (g.level p q) ≤ r*(U+V+2*R+r) := by
  apply Nat.le_trans (length_bound h p q)
  have ha := Nat.mul_le_mul_right U hq
  have hb := Nat.mul_le_mul_right V hp
  have hc := Nat.mul_le_mul_right R hq
  have hd := Nat.mul_le_mul_right R hp
  have he := Nat.mul_le_mul hp hq
  rw [Nat.two_mul]; simp only [Nat.mul_add]; omega

end Grid
end RangeMode.Run
