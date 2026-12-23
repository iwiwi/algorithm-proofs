module
public import Two.Frontier.OrchardBound

@[expose] public section
namespace Two.Walk
open Orchard

def cost (a : Walk) (f : Orchard) := 1+6*(a.paid f/a.src.H^2)-(a.run f).fee/a.src.H^2
def joinCost (a : Walk) (f : Orchard) :=
  2+(a.run f).fee/a.src.H^2+((a.kid false).run (f.kid false)).fee/a.src.H^2+
    ((a.kid true).run (f.kid true)).fee/a.src.H^2

theorem joinPos (a : Walk) (f : Orchard) : 1≤a.joinCost f :=
  Nat.le_trans (by decide : 1≤2) (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))

theorem sumFloor (x y : Nat) {H : Nat} (h : 0 < H) : x/H + y/H ≤ (x+y)/H := by
  rw [Nat.le_div_iff_mul_le h,Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)

variable {a : Walk} {f : Orchard} {l r : Orchard} {x : Deck}

theorem Valid.base (v : a.Valid f) : 1≤a.cost f := by
  have := Nat.div_le_div_right (c:=a.src.H^2) v.credit
  unfold cost
  omega

theorem Valid.positive (v : a.Valid f) (q : 0<a.volume f) : 0<(a.run f).fee/a.src.H^2 := by
  have h := v.ok.valid.large
  have y := Transition.opening a.src.P a.src.tag a.src.H a.src.level a.d a.w.mass (a.trans f)
  rw [vol] at y
  rw [price,bill]
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos h.pos)).mpr
  rw [Nat.one_mul]
  apply Nat.le_trans _ y
  rw [group,←amp_stack,amp_more,amp_more,Nat.pow_two,←Nat.mul_assoc]
  exact Nat.le_mul_of_pos_right _ (h.one _ _ q)

theorem Valid.fit (v : a.Valid f) (q : 0<a.volume f) : 2+(a.run f).fee/a.src.H^2≤a.cost f := by
  have := Nat.div_le_div_right (c:=a.src.H^2) v.credit
  have := v.positive q
  unfold cost
  omega

theorem Valid.main (v : a.Valid f) {x m : Nat} (p : 1≤m) (b : x/a.src.H^2≤m) :
    x ≤ a.src.H^2*(2*m) := by
  have g : x%a.src.H^2 < a.src.H^2 := Nat.mod_lt x (Nat.pow_pos v.ok.valid.large.pos)
  have z := Nat.mod_add_div x (a.src.H^2)
  have y := Nat.mul_le_mul_left (a.src.H^2) (show x/a.src.H^2+1 ≤ 2*m by omega)
  rw [Nat.mul_succ] at y
  omega

theorem Valid.toKid (v : a.Valid (node x l r)) :
    (a.run (node x l r)).fee+(a.kid false).paid l+(a.kid true).paid r≤a.paid (node x l r) := by
  have g := v.good
  rw [Good] at g
  have b : (a.kid false).Finished l := (v.kid g.2.1 false).finish
  have c : (a.kid true).Finished r := (v.kid g.2.1 true).finish
  have e := in_branch (v.high b c)
  have := b.money
  have := c.money
  unfold paid
  omega

theorem Valid.branch (v : a.Valid f) (h : 0<a.src.h) (q : 0<a.volume f) :
    a.joinCost f + (a.kid false).cost (f.kid false) + (a.kid true).cost (f.kid true) ≤
      a.cost f := by
  have p := v.positive q
  cases f with
  | leaf => have u := v.good; rw [Good] at u; have := u.2.1; omega
  | node x l r =>
    have y := v.toKid
    have s : (a.kid false).Valid l := v.kid h false
    have t : (a.kid true).Valid r := v.kid h true
    have H : 0 < a.src.H^2 := Nat.pow_pos v.ok.valid.large.pos
    have a₁ := Nat.div_le_div_right (c:=a.src.H^2) s.credit
    have a₂ := Nat.div_le_div_right (c:=a.src.H^2) t.credit
    have b := Nat.le_trans (sumFloor _ _ H) (Nat.div_le_div_right (c:=a.src.H^2) y)
    have z := Nat.le_trans (Nat.add_le_add_right (sumFloor _ _ H) _) b
    have e (k : Bool) : (a.kid k).src.H = a.src.H := rfl
    simp only [joinCost,cost,e,Orchard.kid,ite_true,Bool.false_eq_true,ite_false] at *
    omega

theorem Valid.limit (v : a.Valid f) (h : 0<a.src.h) :
    (a.kid false).volume (f.kid false)+(a.kid true).volume (f.kid true) ≤ a.volume f := by
  cases f with
  | leaf => have u := v.good; rw [Good] at u; have := u.2.1; omega
  | node x l r =>
    have y : a.d.after l.head.width a.k + a.d.after r.head.width a.k ≤ a.d.after x.width a.k :=
      (Agenda.Valid.split v.good.crown.loc.state.charge a.k).1
    have z := v.ok.mass h
    change a.d.after l.head.width a.k + (a.w.kid false).mass +
      (a.d.after r.head.width a.k + (a.w.kid true).mass) ≤ a.d.after x.width a.k+a.w.mass
    omega

theorem Valid.zero (v : a.Valid f) (h : 0<a.src.h) (q : a.volume f=0) (b : Bool) :
    (a.kid b).volume (f.kid b)=0 := by
  have := v.limit h
  cases b <;> omega

end Two.Walk
