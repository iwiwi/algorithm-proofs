module
public import Two.Frontier.PulseCharge

@[expose] public section
namespace Two

namespace Station

def ledger (P : Int) (b : Bool) (n a c : Nat) (s : Station) :=
  if n=0 then 0 else s.reserve P b + 100000*(a+c)

variable {P : Int} {b z : Bool} {s t : Station} {q : Toll} {H h j f n u a c i m l r : Nat}

theorem ledger_zero (P : Int) (b : Bool) (a c : Nat) (s : Station) :
    ledger P b 0 a c s = 0 := by simp [ledger]

theorem ledger_cap (g : Large H) (v : Done P b H h j f n u z s) (e : f ≤ n)
    (k : a+c ≤ group H j f) :
    ledger P b n a c s ≤ amp H 13 0 (resource H j f n z) := by
  unfold ledger
  split
  · exact Nat.zero_le _
  next hn =>
    have d : group H j f ≤ resource H j f n z :=
      Resource.age (b:=false) g e
    have w : n ≤ resource H j f n z :=
      Resource.width g
    have := v.cost
    have := g.minAmp 12 0 (resource H j f n z)
    have := g.boost 12 0 (resource H j f n z)
    simp only [Nat.reduceAdd] at *
    omega

theorem Step.transfer {m₀ : Nat} (hp : 0 < P) (g : Large H) (d : Step P b s t q)
    (u : q.books ≤ 3*amp H 4 1 m₀) (p : 0<m₀) (fresh : 0 < m)
    (x : a+q.left.changed.size ≤ l) (y : c+q.right.changed.size ≤ r) :
    ledger P b n a c s + total P b s t q ≤ ledger P b m l r t + amp H 5 1 m₀ := by
  have := g.minAmp 4 1 m₀
  have := g.boost 4 1 m₀
  simp only [Nat.reduceAdd] at *
  have := (d.budget hp).1
  unfold Toll.coin Toll.moved at *
  rw [ledger,ledger,ite_eq_right (Nat.ne_of_gt fresh)]
  split <;> omega

end Station

namespace Agenda

/-- Total stored credit, with the age counter paying for vanished entries. -/
def score (d : Agenda) (H j : Nat) (x f : Sizes) :=
  portion 0 f d.len + amp H 17 0 (group H j (d.age x 1))

def payment (d : Agenda) (H j : Nat) (x : Sizes) (k a : Nat) (fee : Sizes) :=
  if d.arrive x k a = 0 then 0
  else portion 0 fee k + amp H 16 0 (group H j (d.arrive x k a))

def Fits (H j : Nat) (d : Agenda) (x f : Sizes) : Prop :=
  ∀ i, 1 ≤ i → i ≤ d.len →
    f i ≤ amp H 13 0 (resource H j (d.after x i) (d.span x i) (decide (i=1)))

variable {H j k a : Nat} {d e : Agenda} {x f g fee : Sizes}

theorem Fits.lose {w : Nat} (p : Large H) (u : Fits H j d x f) (l : 1 ≤ k)
    (v : portion k (d.span x) d.len ≤ w) :
    portion k f d.len ≤ amp H 16 0 (group H j w) := by
  have h (i : Nat) (r : k < i) (h : i ≤ d.len) :
      f i ≤ amp H (23+13) (2+0) (d.span x i) := by
    have b := u i (by omega) h
    rw [amp_stack]
    exact b
  have o := discarded p h v
  rw [amp_stack H 23 2 16 0] at o
  exact o

theorem Fits.cap (p : Large H) (v : Valid H d) (u : Fits H j d x f) :
    d.score H j x f ≤ amp H 37 2 (x 1)+amp H 18 0 (group H j (d.age x 1)) := by
  have r := u 1 (Nat.le_refl 1) v.positive
  have m := u.lose p (Nat.le_refl 1) (v.plain x 1)
  have a := amp_mono H 13 0 (group_grow H j (v.lo x 1))
  have b := p.boost 36 2 (x 1)
  have c := p.boost 17 0 (group H j (d.age x 1))
  have := p.raise (show 16 ≤ 17 by decide) (show 0 ≤ 0 by decide) (group H j (d.age x 1))
  have := p.raise (show 13 ≤ 17 by decide) (show 0 ≤ 0 by decide) (group H j (d.age x 1))
  simp only [resource,span,group_add,amp_add] at r
  rw [group,←amp_stack] at r
  unfold group at *
  simp only [Nat.reduceAdd] at *
  unfold score group
  rw [portion_cons f (by have := v.positive; omega : 0<d.len)]
  simp only [Nat.zero_add]
  omega

theorem Next.paid (p : Large H) (v : Next H d e k) (u : Fits H j d x f)
    (repair : 0 < d.arrive x k a → ∀ i, 1 ≤ i → i ≤ k → f i+fee i ≤ g i+amp H 5 1 (d.arrive x k a))
    (skip : d.arrive x k a = 0 → ∀ i, 1 ≤ i → i ≤ k → f i = g i) :
    d.score H j x f + d.payment H j x k a fee ≤ e.score H j (d.renew x k a) g := by
  have r := u.lose p v.start (d.discard x k a)
  have s := v.pay x a v.start
  have q := amp_mono H 16 0 (group_grow H j (lower_swept d x k a))
  have t := amp_mono H 17 0 (group_grow H j s)
  rw [group_add,amp_add] at t
  unfold score payment
  rw [portion_split _ (Nat.zero_le k) v.stop,v.len,portion_succ _ (Nat.zero_le k)]
  split
  next z =>
    have h : d.swept x k a = 0 := by
      rw [v.noShift x v.start z] at s
      omega
    rw [h,group_zero,show amp H 16 0 0=0 by simp [amp]] at r
    rw [portion_eq (f:=f) (g:=g) (i:=0) (j:=k) (skip z)]
    omega
  next z =>
    have a₁ := Nat.pos_of_ne_zero z
    have b := portion_le (i:=0) (j:=k) (f:=fun i => f i+fee i) (g:=fun i => g i+amp H 5 1 (d.arrive x k a))
      (repair a₁)
    rw [portion_add,portion_add,portion_const,Nat.sub_zero] at b
    have c := amp_hm (Nat.le_trans v.stop v.old.short) 5 1 (d.arrive x k a)
    have l : amp H 6 2 (d.arrive x k a) ≤ amp H 16 0 (group H j (d.swept x k a)) := by
      rw [group,←amp_stack]
      exact Nat.le_trans (p.raise (by decide) (by decide) _) (amp_mono _ _ _
        (lower_swept d x k a))
    have := p.minAmp 16 0 (group H j (d.swept x k a))
    have := p.boost 16 0 (group H j (d.swept x k a))
    simp only [Nat.reduceAdd] at *
    omega

end Agenda
end Two
