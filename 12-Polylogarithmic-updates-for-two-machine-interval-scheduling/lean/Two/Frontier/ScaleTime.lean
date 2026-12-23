module
public import Two.Frontier.Tally

@[expose] public section
namespace Two

/-- The ranks are numbered in chronological order, starting with the
permanent initial view. Rank zero denotes an empty sentinel. -/
structure Agenda where
  len : Nat
  factor : Nat → Nat

namespace Agenda

structure Valid (H : Nat) (d : Agenda) : Prop where
  positive : 1 ≤ d.len
  short : d.len ≤ H
  index : ∀ i, 1 ≤ i → i ≤ d.len → i ≤ d.factor i
  lower : ∀ i, 1 ≤ i → i ≤ d.len → 1 ≤ d.factor i
  bound : ∀ i, 1 ≤ i → i ≤ d.len → d.factor i ≤ H

structure Next (H : Nat) (d e : Agenda) (k : Nat) : Prop where
  old : d.Valid H
  live : e.Valid H
  start : 1 ≤ k
  stop : k ≤ d.len
  len : e.len = k+1
  stay : ∀ i, 1 ≤ i → i ≤ k → d.factor i = e.factor i
  bigger : ∀ i, k < i → i ≤ d.len → d.factor i + (i-k) ≤ e.factor (k+1)

/-- Per-site volume of the retained prefix. Only positive coordinates matter. -/
abbrev Sizes := Nat → Nat

def after (d : Agenda) (x : Sizes) (i : Nat) := portion i x d.len
def load (d : Agenda) (x : Sizes) (i : Nat) := d.factor i * x i
def age (d : Agenda) (x : Sizes) (i : Nat) := d.after (d.load x) i
/-- The span is the unweighted suffix including the current slot.
Rank weights enter the chronological accounts separately. -/
def span (d : Agenda) (x : Sizes) (i : Nat) := x i+d.after x i
def arrive (d : Agenda) (x : Sizes) (k a : Nat) := d.after x k+a

def renew (d : Agenda) (x : Sizes) (k a : Nat) : Sizes :=
  fun i => if i ≤ k then x i else if i = k+1 then d.arrive x k a else 0

variable {d e : Agenda} {i j k H a : Nat} {x l r : Sizes}

theorem width_le (d : Agenda) (x : Sizes) (i : Nat) : x i ≤ d.span x i :=
  Nat.le_add_right ..

theorem endTail (d : Agenda) (x : Sizes) : d.after x d.len = 0 := portion_self ..

theorem gone (d : Agenda) (x : Sizes) : d.age x d.len = 0 := portion_self ..

theorem narrows (d : Agenda) (x : Sizes) (t : i ≤ j) :
    d.after x j ≤ d.after x i := portion_increase t _ _

theorem Valid.lo (h : d.Valid H) (x : Sizes) (i : Nat) : d.after x i ≤ d.age x i :=
  portion_le fun j u v => Nat.le_mul_of_pos_left _ (h.lower j (by omega) v)

theorem Valid.hi (h : d.Valid H) (x : Sizes) (i : Nat) : d.age x i ≤ H*d.after x i := by
  unfold age after
  rw [← portion_mul]
  exact portion_le fun j u v => Nat.mul_le_mul_right _ (h.bound j (by omega) v)

theorem inside (d : Agenda) (x : Sizes) (u : i < j) (v : j ≤ d.len) :
    d.span x j ≤ d.after x i := by
  have r := d.narrows x (show i ≤ j-1 by omega)
  unfold after at r
  rw [portion_cons x (by omega),Nat.sub_add_cancel (by omega : 1≤j)] at r
  exact r

/-- Each discarded assignment is charged once for every discarded
batch at least as old as its current one. -/
def swept (d : Agenda) (x : Sizes) (k a : Nat) :=
  portion k (fun j => (j-k)*x j) d.len + a

theorem sweep_eq (n k : Nat) (x : Sizes) :
    portion k (fun j => portion (j-1) x n) n = portion k (fun j => (j-k)*x j) n := by
  by_cases e : k<n
  · rw [portion_cons _ e, Nat.add_sub_cancel, sweep_eq n (k+1) x,portion_cons (fun j => (j-k)*x j) e,
      Nat.add_sub_cancel_left,Nat.one_mul,portion_cons x e,Nat.add_assoc]
    congr 1
    rw [←portion_add]
    apply portion_eq
    intro j l r
    rw [show j-k=j-(k+1)+1 from by omega,Nat.succ_mul,Nat.add_comm]
  rw [portion_nil (by omega : n≤k), portion_nil (by omega : n≤k)]
termination_by n-k

/-- Count the unweighted suffixes, including each slot's own mass. -/
theorem plainSum (d : Agenda) (x : Sizes) (k : Nat) :
    portion k (fun j => x j+d.after x j) d.len =
      portion k (fun j => (j-k)*x j) d.len := by
  rw [←sweep_eq]
  apply portion_eq
  intro j l r
  rw [portion_cons x (show j-1 < d.len by omega),Nat.sub_add_cancel (by omega : 1 ≤ j)]
  rfl

theorem Valid.plain (h : d.Valid H) (x : Sizes) (k : Nat) :
    portion k (fun j => x j+d.after x j) d.len ≤ d.age x k := by
  rw [plainSum]
  exact portion_le fun j u v => Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.sub_le j k) (h.index j (by omega) v))

theorem discard (d : Agenda) (x : Sizes) (k a : Nat) :
    portion k (d.span x) d.len ≤ d.swept x k a := by
  unfold swept
  rw [←plainSum]
  exact Nat.le_add_right ..

theorem lower_swept (d : Agenda) (x : Sizes) (k a : Nat) :
    d.arrive x k a ≤ d.swept x k a :=
  Nat.add_le_add_right (portion_le fun j u _ => Nat.le_mul_of_pos_left _ (by omega)) _

theorem Valid.older (_h : d.Valid H) (x : Sizes) (u : 1 < i) (v : i ≤ d.len) :
    d.after x (i-1) ≤ d.span x i := by
  unfold span after
  rw [portion_cons _ (by omega),Nat.sub_add_cancel (Nat.le_of_lt u)]
  exact Nat.le_refl _

theorem Valid.split (h : ∀ i, 1 ≤ i → i ≤ d.len → l i+r i ≤ x i) (j : Nat) :
    d.after l j + d.after r j ≤ d.after x j ∧
    d.age l j+d.age r j ≤ d.age x j := by
  unfold age after
  rw [←portion_add,←portion_add]
  refine ⟨portion_le fun i e f => h i (by omega) f,portion_le ?_⟩
  intro i e f
  simp only [load,←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (h i (by omega) f)

theorem renew_at (d : Agenda) (x : Sizes) (a : Nat) (u : i ≤ k) :
    d.renew x k a i = x i := ite_eq_left u

theorem renew_end (d : Agenda) (x : Sizes) (k a : Nat) :
    d.renew x k a (k+1) = d.arrive x k a := by simp [renew]; omega

theorem Next.head (h : Next H d e k) (x : Sizes) (a : Nat) :
    e.age (d.renew x k a) k = e.factor (k+1)*d.arrive x k a := by
  unfold age after
  rw [h.len,portion_succ _ (Nat.le_refl _),portion_self,Nat.zero_add,load,renew_end]

theorem Next.born (h : Next H d e k) (x : Sizes) (a : Nat) :
    e.after (d.renew x k a) (k+1) = 0 ∧ e.span (d.renew x k a) (k+1) = d.arrive x k a := by
  have y := e.endTail (d.renew x k a)
  rw [h.len] at y
  exact ⟨y,by rw [span,y,Nat.add_zero,renew_end]⟩

theorem Next.added (h : Next H d e k) (x : Sizes) (a : Nat) (t : i ≤ k) :
    e.after (d.renew x k a) i = d.after x i+a := by
  have b : portion i (d.renew x k a) k = portion i x k :=
    portion_eq fun _ _ u => renew_at _ _ _ u
  rw [after,h.len,portion_succ _ t,b,renew_end,arrive,after,after,
    portion_split x t h.stop,Nat.add_assoc]

theorem Next.unchanged (h : Next H d e k) (x : Sizes) (a : Nat) (t : i ≤ k) :
    d.age x i+e.age (d.renew x k a) k = e.age (d.renew x k a) i+d.age x k := by
  have b : portion i (d.load x) k = portion i (e.load (d.renew x k a)) k := by
    apply portion_eq
    intro j l r
    rw [load,load,h.stay j (by omega) r,renew_at _ _ _ r]
  unfold age after
  rw [portion_split _ t h.stop,portion_split (e.load _) t (by have := h.len; omega)]
  omega

theorem Next.earn (h : Next H d e k) (x : Sizes) (a : Nat) (t : i ≤ k) :
    d.age x i+portion k (fun j => (j-k)*x j) d.len + (k+1)*a ≤ e.age (d.renew x k a) i := by
  have u : d.age x k + portion k (fun j => (j-k)*x j) d.len ≤ e.factor (k+1)*d.after x k := by
    unfold age after
    rw [←portion_add,←portion_mul]
    apply portion_le
    intro j l r
    have p := Nat.mul_le_mul_right (x j) (h.bigger j l r)
    rw [Nat.add_mul] at p
    exact p
  have v := Nat.mul_le_mul_right a (h.live.index (k+1) (Nat.succ_pos _) (Nat.le_of_eq h.len.symm))
  have g := h.unchanged x a t
  rw [h.head,arrive,Nat.mul_add] at g
  omega

theorem Next.pay (h : Next H d e k) (x : Sizes) (a : Nat) (t : i ≤ k) :
    d.age x i+d.swept x k a ≤ e.age (d.renew x k a) i := by
  have := h.earn x a t
  have : a ≤ (k+1)*a := Nat.le_mul_of_pos_left a (Nat.succ_pos k)
  unfold swept; omega

theorem Next.increase (h : Next H d e k) (x : Sizes) (a : Nat) (t : i ≤ k) :
    d.age x i+d.arrive x k a ≤ e.age (d.renew x k a) i :=
  Nat.le_trans (Nat.add_le_add_left (lower_swept ..) _) (h.pay x a t)

theorem Next.noShift (h : Next H d e k) (x : Sizes) (t : i ≤ k)
    (s : d.arrive x k a = 0) : e.age (d.renew x k a) i = d.age x i := by
  have p := h.unchanged x a t
  rw [h.head,s,Nat.mul_zero] at p
  have := h.old.hi x k
  unfold arrive at s
  rw [show d.after x k=0 by omega,Nat.mul_zero] at this
  omega

end Agenda
end Two
