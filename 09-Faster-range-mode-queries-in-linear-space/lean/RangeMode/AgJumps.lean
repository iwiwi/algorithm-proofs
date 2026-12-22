module

public import RangeMode.AgAddress

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Jump Sweep

variable {I : Type} {e : Env I} {m b : I → Mem} {t n x y v d Q r : I → Nat}

theorem Room.three (h : Room e) : Know e (fun _ => 3) := by
  apply Know.lit
  intro i
  have hw : 1 < (e.a i).w := by
    apply Nat.lt_of_not_ge
    intro hh
    exact Nat.not_le.mpr (h.width i) (Nat.pow_le_pow_right (by decide) hh)
  exact Nat.lt_of_lt_of_le (by decide : 3<2^2) (Nat.pow_le_pow_right (by decide) hw)

theorem Addr.pair (h : Addr e x) (k : Addr e y) (w : Addr e t) (he : Room e) :
    Addr e (fun i => Digits.pair (t i) (x i) (y i)) :=
  (h.mul w he).add k he

theorem Reader.pop (ht : Know e t) (hb : Reader e b) (hx : Know e x) (hy : Know e y)
    (he : Room e) : Know e (fun i => Jump.pop (t i) (b i) (x i) (y i)) :=
  (hb.atAddr (hx.addr.pair hy.addr ht.addr he)).pos

theorem Reader.jump (hm : Reader e m) (hb : Reader e b) (he : Room e)
    (ht : Know e t) (hn : Know e n) (hx : Know e x) (hy : Know e y) :
    Know e (fun i => Jump.refineAt (t i) (n i) (b i) (m i) (x i) (y i)) := by
  have h := hm.move (hy.addr.mul he.three.addr he)
  have hr := Reader.pop ht hb (h.nat he.one) (hx.mod ht) he
  have hb' := hy.addr.add (hr.sub he.one).addr he
  have hv := (hm.move (hb'.mul he.three.addr he)).nat he.two
  have he' := hn.leIf hy hy ((h.nat (Know.zero _)).eqIf (hx.div ht)
    (hr.eqIf (Know.zero _) hy hv) hy)
  apply he'.congr
  intro i
  simp only [Jump.refineAt]
  repeat' first | split | rfl
  all_goals
    first
    | solve | omega
    | congr 5 <;> omega

theorem Reader.four (hm : Reader e m) (he : Room e)
    (hp : Know e n) (ht : Know e t) (hx : Know e x)
    (hz : Word e (fun i => 2^t i))
    (hw : Word e (fun i => n i*t i*t i*t i*t i)) :
    Know e (fun i => Four.read (n i) (t i) (m i) (x i)) := by
  have hv := hm.nat (Know.zero _)
  have hb := hm.view he.one
  have hg := hb.move ((ht.pow hz).addr.mul ht.addr he)
  have ha := hg.view hp
  have hs := hv.addr.mul he.three.addr he
  have hc := ha.move hs
  have hd := hc.move hs
  have hf := hd.move hs
  have hj := hx.div ht
  have hk := hj.div ht
  have hl := hk.div ht
  have hy := hg.nat (hl.div ht)
  have h₀ := ha.jump hb he ht hv hl hy
  have h₁ := hc.jump hb he ht hv hk h₀
  have h₂ := hd.jump hb he ht hv hj h₁
  have h₃ := hf.jump hb he ht hv hx h₂
  have hn := ((((hp.addr.mul ht.addr he).mul ht.addr he).mul ht.addr he).mul ht.addr he).know hw
  exact hn.leIf hx hv h₃

end RangeMode.AG
