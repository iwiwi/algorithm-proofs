module

public import RangeMode.AgBind

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I : Type} {e : Env I} {x y z t : I → Nat}

/-- Taking an operand from a register does not require a range premise.
The result expression of each primitive must agree with its actual word operation. -/
theorem Know.op (hx : Know e x) (hy : Know e y) (o : Op)
    (he : ∀ i, x i < 2^(e.a i).w → y i < 2^(e.a i).w →
      o.apply (e.a i).w (x i) (y i)=z i) : Know e z := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := hx k ρ hp
  obtain ⟨c,D,hc⟩ := hy (k+1) ρ (hp.weaken (Nat.le_succ _))
  refine ⟨b.seq (c.seq (Block.bin k o k (k+1))),C+(D+1),?_⟩
  intro i r m hr hv
  obtain ⟨u,gu,eu,ux⟩ := hb i r m hr hv
  obtain ⟨v,gv,ev,vy⟩ := hc i u m (hr.extend hp eu) (gu.valid hv)
  have vx := (ev _ (Nat.lt_succ_self _)).trans ux
  have va := gv.valid (gu.valid hv)
  have eq : o.apply (e.a i).w (v k) (v (k+1)) = z i := by
    rw [vx,vy]
    exact he i (vx ▸ va.1 k) (vy ▸ va.1 (k+1))
  refine ⟨_,(gu.seq (gv.seq (Goes.bin_eq k o k (k+1) eq))).le (by simp),?_,by simp [put]⟩
  exact ((ev.weaken (Nat.le_succ _)).trans eu).put (Nat.le_refl _) _

theorem Know.load (hx : Know e x) (hv : ∀ i, x i < e.seen i)
    (ha : ∀ i, x i < (e.a i).hi) :
    Know e (fun i => e.m i (x i)) := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := hx k ρ hp
  refine ⟨b.seq (Block.get k k),C+1,?_⟩
  intro i r m hr h
  obtain ⟨u,gu,eu,ux⟩ := hb i r m hr h
  refine ⟨_,gu.seq (Goes.get k (j:=k) (by rw [ux]; exact ha i)),eu.put (Nat.le_refl _) _,?_⟩
  rw [put,ite_eq_left rfl,ux,hr.mem _ (hv _)]

theorem Know.add (hx : Know e x) (hy : Know e y) (h : Word e (fun i => x i+y i)) :
    Know e (fun i => x i+y i) :=
  hx.op hy .add (fun i _ _ => Nat.mod_eq_of_lt (h i))

theorem Know.mul (hx : Know e x) (hy : Know e y) (h : Word e (fun i => x i*y i)) :
    Know e (fun i => x i*y i) :=
  hx.op hy .mul (fun i _ _ => Nat.mod_eq_of_lt (h i))

theorem Know.minus (hx : Know e x) (hy : Know e y) (h : ∀ i, y i ≤ x i) :
    Know e (fun i => x i-y i) := by
  apply hx.op hy .sub
  intro i hl _
  change (x i+2^(e.a i).w-y i)%2^(e.a i).w=x i-y i
  have := h i
  rw [show x i+2^(e.a i).w-y i=x i-y i+2^(e.a i).w by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem Know.div (hx : Know e x) (hy : Know e y) :
    Know e (fun i => x i/y i) :=
  hx.op hy .div (fun _ hl _ => Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hl))

theorem Know.mod (hx : Know e x) (hy : Know e y) :
    Know e (fun i => x i%y i) :=
  hx.op hy .rem (fun _ hl _ => Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hl))

theorem Know.shr (hx : Know e x) (hy : Know e y) :
    Know e (fun i => x i/2^y i) := by
  apply hx.op hy .shr
  intro i hl _
  exact Bin.sound (a:=.shift) (M:=2^(e.a i).w)
    ⟨fun h => False.elim (h rfl),fun h => by cases h⟩ (Nat.le_refl _) hl

theorem Know.shl (hx : Know e x) (hy : Know e y) (h : Word e (fun i => x i*2^y i)) :
    Know e (fun i => x i*2^y i) := by
  apply hx.op hy .shl
  intro i _ _
  have hh : x i*2^y i < 2^(e.a i).w := h i
  unfold Op.apply
  simp only [Nat.shiftLeft_eq]
  split
  · exact Nat.mod_eq_of_lt hh
  rename_i hn
  have he : x i=0 := by
    apply Classical.byContradiction; intro hp
    exact Nat.not_lt.mpr (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hn))
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp))) hh
  simp [he]

theorem Know.pow (hy : Know e y) (h : Word e (fun i => 2^y i)) :
    Know e (fun i => 2^y i) := by
  have ho : Know e (fun _ => 1) :=
    Know.lit 1 (fun i => Nat.lt_of_le_of_lt (Nat.pow_pos (by decide)) (h i))
  exact (ho.shl hy (by intro i; simpa using h i)).congr (fun _ => Nat.one_mul _)

end RangeMode.AG
