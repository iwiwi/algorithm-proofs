module

public import Interval.LiveStage

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}


variable {w : Params} {t t' : Tree τ} {s u : Frames τ} {money age c d k : Nat}

theorem skew_payment (ht : t.height ≤ Direct.height w.w)
    (charge : k+t'.credit ≤ t.credit + 2*t.height)
    (size : t'.size ≤ t.size+1) :
    2+k+rebuildRate w*(k+line w)+backing w (age+1) t'+tilt w t' ≤
      backing w age t+tilt w t+roundRate w := by
  have h : t.height ≤ 6*line w := by unfold Direct.height at ht; unfold line; omega
  have pay := Nat.mul_le_mul_left (2*rebuildRate w) charge
  have good := Nat.mul_le_mul_left (2*rebuildRate w) (Nat.mul_le_mul_left 2 h)
  have pos : 1 ≤ line w := Nat.succ_pos _
  have sq : line w ≤ line w * line w := Nat.le_mul_of_pos_right _ pos
  have steps : k ≤ line w*k := Nat.le_mul_of_pos_left _ pos
  have small : Direct.factor w.w = 512*line w := rfl
  unfold tilt backing
  rw [Nat.mul_succ (Direct.factor w.w)]
  simp only [small,roundRate,rebuildRate,Nat.pow_two,Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm (line w) 2,Nat.mul_left_comm (line w) 6] at pay good ⊢
  omega

theorem before_price {fixed work : Nat} (ht : t.height ≤ Direct.height w.w)
    (charge : k+t'.credit ≤ t.credit + 2*t.height)
    (size : t'.size ≤ t.size+1)
    (ledger : money+c = account w age t s) (saved : fund w.w u = fund w.w s)
    (cost : fixed ≤ block w*(2+k))
    (pay : work + block w*c ≤ block w*(rebuildRate w*(k+line w)+d)) :
    fixed+work+block w*account w (age+1) t' u ≤ block w*(money+d+roundRate w) := by
  have h := skew_payment (age:=age) ht charge size
  have bound :
      2+k+rebuildRate w*(k+line w)+account w (age+1) t' u ≤ money+c+roundRate w := by
    unfold account at ledger ⊢
    omega
  have hi := Nat.mul_le_mul_left (block w) bound
  rw [Nat.mul_add _ (2+k+_),Nat.mul_add _ (2+k),
    Nat.mul_add _ (money+c),Nat.mul_add _ money] at hi
  rw [Nat.mul_add _ (rebuildRate _ * _)] at pay
  rw [Nat.mul_add _ (money+d),Nat.mul_add _ money]
  omega

theorem put_price {x : Token τ} (bal : t.balanced) (short : t.height ≤ Direct.height w.w)
    (small : (t.insert x).tree.height ≤ Direct.height w.w) :
    Meter.putPrice w x t (path x t) (t.insert x).moved.length ≤
      block w * (2+(t.insert x).moved.length) := by
  have h := Meter.put_price bal short small
  have le : Direct.tariff w ≤ block w := by unfold Direct.tariff block; omega
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) h) (Nat.mul_le_mul_right _ le)

theorem pop_price {n : Nat} (len : n ≤ w.w+2) :
    Direct.factor w.w*n ≤ rebuildRate w*(0+line w) := by
  have h := Nat.mul_le_mul_left (Direct.factor w.w)
    (show n ≤ 2*line w by unfold line; omega)
  have eq : Direct.factor w.w = 512*line w := rfl
  simp only [eq,rebuildRate,Nat.zero_add,Nat.mul_assoc,Nat.mul_left_comm (line w) 2] at *
  omega

end Interval.Live
