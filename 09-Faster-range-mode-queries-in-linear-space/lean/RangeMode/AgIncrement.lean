module

public import RangeMode.AgOdometer

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Monitor

variable {I : Type} {e : Env I} {d h j w : I → Nat}

theorem Region.increment (p : Region e d d h) (hw : ∀ i, w i=(e.a i).w)
    (hb : ∀ i k, k<h i → e.m i (d i+k)=candidate (w i) (h i) (j i) k) :
    Act e (fill e d h (fun i => candidate (w i) (h i) (j i+1)))
      (fun i => steps (h i) (h i)) := by
  let v i := candidate (w i) (h i) (j i+1)
  let r i k := paint (e.m i) (d i) k (v i)
  apply (Act.times (v:=r) (τ:=fun i _ => h i) p.room (p.length.pull p.fixed) _ _).mono
  · intro i; rw [total_const,steps,Nat.mul_succ,Nat.add_comm]; exact Nat.le_refl _
  · intro i; rw [show r i 0=e.m i from paint_zero ..]; exact EqTo.refl _ _
  let g := e.stage h r
  have hf := e.stage_refines h r p.visible p.room.mem
    (fun _ _ _ => paint_prefix (Nat.le_refl _))
  have he := p.room.stage h r
  have hi := Know.counter e h r
  have hd := p.base.pull hf
  have bound (b : Iter h) : d b.i+b.j<g.seen b :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.lt _) (p.fit b.i)
  have ha := hd.add hi (he.atWord bound)
  have hx : Know g (fun b => candidate (w b.i) (h b.i) (j b.i) b.j) := by
    apply (he.load ha bound).congr
    intro b
    change paint _ _ _ _ _=_
    rw [paint,ite_eq_right (by omega),hb _ _ b.lt]
  have hc : Test g (fun b => carryIn (w b.i) (h b.i) (j b.i) b.j) (fun b => h b.i) := by
    refine (Test.every (t:=fun _ => 0) he hi ?_).mono (fun b => by
      rw [steps,Nat.mul_one]; exact Nat.le_of_lt b.lt)
    intro J u f k hu hk hl
    have hb' (i : J) : d (f i).i+k i<u.seen i :=
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.add_lt_add_left (hl i) _) (bound (f i))) (hu.seen i)
    have ht := he.pull hu
    have hl' := ht.load ((hd.pull hu).add hk (ht.atWord hb')) hb'
    apply Flag.congr (Flag.eq ht hl' (Know.zero _))
    intro i
    have hh := hu.mem i _ (Nat.lt_trans (Nat.add_lt_add_left (hl i) _) (bound (f i)))
    exact congrArg (fun x => decide (x=0))
      (hh.trans (paint_take (v:=v (f i).i) (hl i)))
  have hy : Eval g (fun b => v b.i b.j) (fun b => h b.i) := by
    have ho := hx.op (z:=fun b => Op.apply .add (w b.i)
      (candidate (w b.i) (h b.i) (j b.i) b.j) 1) he.one .add (fun b _ _ => by rw [hw]; rfl)
    exact (hc.choose ho hx).congr (fun b => tick_digit _ _ _ _ b.lt)
  apply (Act.write he ha hy (fun b => Nat.le_trans (p.low b.i) (Nat.le_add_right ..)) bound).congr
  intro b
  change EqTo _ (put (paint _ _ _ (v b.i)) (d b.i+b.j) (v b.i b.j)) _
  rw [paint_succ]
  exact EqTo.refl _ _

end RangeMode.AG
