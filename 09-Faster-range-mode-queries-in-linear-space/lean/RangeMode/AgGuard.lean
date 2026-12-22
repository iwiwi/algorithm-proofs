module

public import RangeMode.AgNumeric

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I : Type} {e : Env I} {x y z t u : I → Nat}

theorem Eval.casesLE (hx : Know e x) (hy : Know e y)
    (hl : Eval (e.cut (fun i => x i ≤ y i)) (fun j => z j.val) (fun j => t j.val))
    (hr : Eval (e.cut (fun i => y i < x i)) (fun j => z j.val) (fun j => t j.val)) :
    Eval e z t := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := hx k ρ hp
  obtain ⟨c,D,hc⟩ := hy (k+1) ρ (hp.weaken (Nat.le_succ _))
  obtain ⟨l,L,le⟩ := hl k ρ hp
  obtain ⟨f,F,fe⟩ := hr k ρ hp
  refine ⟨b.seq (c.seq (Block.branch k (k+1) l f)),(C+D+2)+(L+F),?_⟩
  intro i r m hh hv
  obtain ⟨u,gu,eu,ux⟩ := hb i r m hh hv
  obtain ⟨v,gv,ev,vy⟩ := hc i u m (hh.extend hp eu) (gu.valid hv)
  have vx := (ev _ (Nat.lt_succ_self _)).trans ux
  have va := gv.valid (gu.valid hv)
  have eq := (ev.weaken (Nat.le_succ _)).trans eu
  have vh := hh.extend hp eq
  rcases show x i≤y i ∨ y i<x i by omega with h|h
  · obtain ⟨q,gq,eq',hq⟩ := le ⟨i,h⟩ v m ⟨vh.regs,vh.mem⟩ va
    refine ⟨q,(gu.seq (gv.seq (Goes.yes (i:=k) (j:=k+1)
      (by rw [vx,vy]; exact h) gq))).le ?_,eq'.trans eq,hq⟩
    dsimp only
    rw [Nat.mul_one,Nat.mul_one,Nat.add_mul,Nat.add_mul L F]
    have := Nat.le_mul_of_pos_right (C+D+2) (by omega : 0<t i+1)
    omega
  obtain ⟨q,gq,eq',hq⟩ := fe ⟨i,h⟩ v m ⟨vh.regs,vh.mem⟩ va
  refine ⟨q,(gu.seq (gv.seq (Goes.no (i:=k) (j:=k+1)
    (by rw [vx,vy]; exact h) gq))).le ?_,eq'.trans eq,hq⟩
  dsimp only
  rw [Nat.mul_one,Nat.mul_one,Nat.add_mul,Nat.add_mul L F]
  have := Nat.le_mul_of_pos_right (C+D+2) (by omega : 0<t i+1)
  omega

theorem Know.casesLE (hx : Know e x) (hy : Know e y)
    (hl : Know (e.cut (fun i => x i ≤ y i)) (fun j => z j.val))
    (hr : Know (e.cut (fun i => y i < x i)) (fun j => z j.val)) :
    Know e z := Eval.casesLE (t:=fun _ => 0) hx hy hl hr

theorem Know.leIf (hx : Know e x) (hy : Know e y) (hz : Know e z) (hu : Know e u) :
    Know e (fun i => if x i ≤ y i then z i else u i) := by
  apply casesLE hx hy
  · exact (hz.cut _).congr (fun j => (ite_eq_left j.property).symm)
  exact (hu.cut _).congr (fun j => (ite_eq_right (Nat.not_le.mpr j.property)).symm)

theorem Know.ltIf (hx : Know e x) (hy : Know e y) (hz : Know e z) (hu : Know e u) :
    Know e (fun i => if x i < y i then z i else u i) :=
  (hy.leIf hx hu hz).congr (fun i => by split <;> split <;> first | rfl | omega)

theorem Know.eqIf (hx : Know e x) (hy : Know e y) (hz : Know e z) (hu : Know e u) :
    Know e (fun i => if x i = y i then z i else u i) :=
  (hx.leIf hy (hy.leIf hx hz hu) hu).congr (fun _ => by
    repeat' first | split | rfl | omega)

theorem Know.sub (hx : Know e x) (hy : Know e y) :
    Know e (fun i => x i-y i) := by
  apply casesLE hy hx
  · exact (hx.cut _).minus (hy.cut _) (fun j => j.property)
  exact (Know.zero _).congr (fun j => (Nat.sub_eq_zero_of_le (Nat.le_of_lt j.property)).symm)

theorem Know.min (hx : Know e x) (hy : Know e y) :
    Know e (fun i => min (x i) (y i)) :=
  (hx.leIf hy hx hy).congr (fun _ => by split <;> omega)

theorem Know.max (hx : Know e x) (hy : Know e y) :
    Know e (fun i => max (x i) (y i)) :=
  (hx.leIf hy hy hx).congr (fun _ => by split <;> omega)

end RangeMode.AG
