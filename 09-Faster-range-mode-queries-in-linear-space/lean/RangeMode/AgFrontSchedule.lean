module

public import RangeMode.AgLog

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Cross.Wide (factorW)

namespace Subject

theorem right (i : Subject) : i.a.r=(i.a.L / factorW Bulk.standard 1).log2 := by
  rw [i.link.schedule.top]
  exact (Fine.plan Bulk.standard _ i.high).property.2.2.1

theorem subright (i : Subject) : i.a.v=i.a.r-(i.a.r.log2+1) :=
  (Fine.plan Bulk.standard _ i.high).property.2.2.2.1

theorem stride (i : Subject) :
    i.a.b=(i.a.L-i.a.r-i.a.v-i.a.r-i.a.r)/2 := by
  have hb := i.link.clock.formula
  have hr := i.right
  rw [i.link.schedule.top] at hr
  dsimp only at hb
  rw [←hr,←i.subright] at hb
  change 2^i.a.b=_ at hb
  replace hb := congrArg Nat.log2 hb
  rw [Nat.log2_two_pow,Nat.log2_two_pow] at hb
  rw [i.link.schedule.top]; omega

end Subject

namespace Front

def clock (i : Front) := 2*i.n

theorem clockWord : Word env clock :=
  fun i => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2≤128))
    (Concrete.cap_fits i.pos)

theorem clockKnown : Know env clock := room.two.mul length clockWord

theorem logBudget (i : Front) : i.a.L≤clock i := by
  rw [i.link.schedule.top]; exact i.link.clock.len

theorem sizeKnown : Eval env (fun i => i.a.L) clock := by
  have h := length.logSteps room clockKnown clockWord (fun i => by
    have := i.link.clock.len; exact Nat.le_trans (Nat.le_succ _) this)
  apply (h.add (room.one.eval _) (clockWord.le fun i => i.link.clock.len)).congr
  exact fun i => i.link.schedule.top.symm

theorem rKnown : Eval env (fun i => i.a.r) clock := by
  have h : Know env (fun _ => factorW Bulk.standard 1) :=
    Know.lit _ (clockWord.le (fun i => Nat.le_trans i.link.clock.enough i.link.clock.len))
  apply ((sizeKnown.div (h.eval _)).logSteps room clockKnown clockWord _
    (fun i => Nat.le_refl _)).congr (fun i => i.right.symm)
  intro i; rw [←i.right]; apply Nat.le_trans _ (logBudget i)
  have := i.a.ord; unfold Band.Params.L; omega

theorem vKnown : Eval env (fun i => i.a.v) clock := by
  have hl : ∀ i : Front, i.a.r.log2+1≤clock i := by
    intro i
    have := Nat.log2_le_self i.a.r
    have := i.a.ord; have := i.a.big
    have hx := logBudget i; unfold Band.Params.L at hx
    omega
  have h := rKnown.logSteps room clockKnown clockWord
    (fun i => Nat.le_trans (Nat.le_succ _) (hl i)) (fun _ => Nat.le_refl _)
  exact (rKnown.sub (h.add (room.one.eval _) (clockWord.le hl))).congr
    (fun i => i.subright.symm)

theorem bKnown : Eval env (fun i => i.a.b) clock := by
  apply (((((sizeKnown.sub rKnown).sub vKnown).sub rKnown).sub rKnown).div
    (room.two.eval _)).congr (fun i => i.stride.symm)

theorem qKnown : Eval env (fun i => i.a.q) clock :=
  (sizeKnown.sub bKnown).congr (fun _ => Nat.add_sub_cancel _ _)

end Front

end RangeMode.AG
