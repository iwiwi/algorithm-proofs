module

public import RangeMode.AgPermutation

@[expose] public section

namespace RangeMode.AG
open Bulk Digits

structure Stripe {I : Type} (e : Env I) (T : Tile) (z : Nat) (k r b q C : I → Nat) : Prop where
  room : Room e
  zpos : 0<z
  base : Word e (fun _ => radix T z)
  rows : Word e (fun i => q i*T.R^k i)
  cols : Word e (fun i => C i*z^k i*T.D^k i)
  K : Know e k
  R : Know e r
  B : Know e b
  row : ∀ i, r i<q i
  lane : ∀ i, b i<C i

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {T : Tile} {z : Nat}
  {k r b q C j x : I → Nat}

theorem Stripe.pull (h : Stripe e T z k r b q C) (hf : Refines e g f) :
    Stripe g T z (fun i => k (f i)) (fun i => r (f i)) (fun i => b (f i))
      (fun i => q (f i)) (fun i => C (f i)) :=
  ⟨h.room.pull hf,h.zpos,h.base.pull hf,h.rows.pull hf,h.cols.pull hf,h.K.pull hf,
    h.R.pull hf,h.B.pull hf,fun _ => h.row _,fun _ => h.lane _⟩

theorem Stripe.Z (h : Stripe e T z k r b q C) : Know e (fun _ => z) :=
  Know.lit _ (h.base.le (fun _ => Nat.le_mul_of_pos_left _ (Nat.mul_pos T.hr T.hd)))

theorem Stripe.rad (h : Stripe e T z k r b q C) : Know e (fun _ => radix T z) :=
  Know.lit _ h.base

theorem Stripe.D (h : Stripe e T z k r b q C) : Know e (fun _ => T.D) :=
  Know.lit _ (h.base.le (fun _ => Nat.le_trans (Nat.le_mul_of_pos_left _ T.hr)
    (Nat.le_mul_of_pos_right _ h.zpos)))

theorem Stripe.W (h : Stripe e T z k r b q C) : Know e (fun _ => T.R) :=
  Know.lit _ (h.base.le (fun _ => Nat.le_trans (Nat.le_mul_of_pos_right _ T.hd)
    (Nat.le_mul_of_pos_right _ h.zpos)))

theorem Stripe.digit (h : Stripe e T z k r b q C) (hj : Know e j)
    (hx : Know e x) (hl : ∀ i, x i≤k i) :
    Eval e (fun i => blockDigit T z (j i) (x i)) k :=
  ((hj.digitQuot h.rad hx h.room).mono hl).mod (h.rad.eval _)

theorem Stripe.forward (h : Stripe e T z k r b q C) (hj : Know e j) :
    Eval e (fun i => lanePrefix T z (k i) (b i) (j i) (k i))
      (fun i => steps (k i) (k i)) := by
  let a := fun i => lanePrefix T z (k i) (b i) (j i)
  apply sweep (a:=a) (t:=k) h.room h.K h.B
  intro J g f m hf hm hl hv
  have hg := h.pull hf
  have hx := (hg.K.sub hm).sub hg.room.one
  have hd := (hg.digit (hj.pull hf) hx (fun _ => by omega)).mod (hg.Z.eval _)
  have hw : Word g (fun i => a (f i) (m i+1)) := by
    intro i
    apply Nat.lt_trans (lane_lt T h.zpos (h.lane (f i)) _ _ _)
    exact Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.zpos (hl i)))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos T.hd))) (hg.cols i)
  have hh : Word g (fun i => pair z (a (f i) (m i))
      (blockDigit T z (j (f i)) (k (f i)-m i-1)%z)) := by
    intro i
    dsimp only; rw [Nat.sub_sub]; exact hw i
  apply ((hv.eval _).pair hd (hg.Z.eval _) hh).congr
  intro i; rw [Nat.sub_sub]; rfl

theorem Stripe.first (h : Stripe e T z k r b q C) (hj : Know e j)
    (hl : ∀ i, j i<radix T z^k i) :
    Eval e (fun i => (T.physical z (k i) (r i) (b i) (j i)).1)
      (fun i => steps (k i) (k i)) := by
  let a := fun i m => (unwind T z (k i) (r i) (b i) (j i) m).1
  apply Eval.congr (x:=fun i => a i (k i))
  · apply sweep (a:=a) (t:=k) h.room h.K h.R
    intro J g f m hf hm hb hv
    have hg := h.pull hf
    have hd := hg.digit (hj.pull hf) hm (fun i => Nat.le_of_lt (hb i))
    have hw : Word g (fun i => pair T.R (a (f i) (m i)) (blockDigit T z (j (f i)) (m i)/z/T.D)) := by
      intro i
      have hh := (unwind_lt T h.zpos (h.row (f i)) (h.lane (f i)) (hb i) (j (f i))).1
      rw [unwind_next (hb i)] at hh
      exact Nat.lt_trans hh (hg.rows i)
    apply ((hv.eval _).pair ((hd.div (hg.Z.eval _)).div (hg.D.eval _)) (hg.W.eval _) hw).congr
    intro i; unfold a; rw [unwind_next (k:=k (f i)) (hb i)]
  intro i; unfold a; rw [unwind_eq (hl i)]

theorem Stripe.second (h : Stripe e T z k r b q C) (hj : Know e j)
    (hl : ∀ i, j i<radix T z^k i) :
    Eval e (fun i => (T.physical z (k i) (r i) (b i) (j i)).2)
      (fun i => steps (k i) (k i)) := by
  let a := fun i m => (unwind T z (k i) (r i) (b i) (j i) m).2
  apply Eval.congr (x:=fun i => a i (k i))
  · apply (h.forward hj).letVal
    intro v hu start
    apply sweep (a:=a) (t:=k) (h.room.pull hu) (h.K.pull hu) start
    intro J g f m hf hm hb hv
    have hg := h.pull (hu.trans hf)
    have hd := hg.digit (hj.pull (hu.trans hf)) hm (fun i => Nat.le_of_lt (hb i))
    have hw : Word g (fun i => pair T.D (a (f i) (m i)) (blockDigit T z (j (f i)) (m i)/z%T.D)) := by
      intro i
      have hh := (unwind_lt T h.zpos (h.row (f i)) (h.lane (f i)) (hb i) (j (f i))).2
      rw [unwind_next (hb i)] at hh
      exact Nat.lt_trans hh (hg.cols i)
    apply ((hv.eval _).pair ((hd.div (hg.Z.eval _)).mod (hg.D.eval _)) (hg.D.eval _) hw).congr
    intro i; unfold a; rw [unwind_next (k:=k (f i)) (hb i)]; rfl
  intro i; unfold a; rw [unwind_eq (hl i)]

structure Entries (e : Env I) (n m : I → Nat) (X : I → Matrix) : Prop where
  get : ∀ {J : Type} {g : Env J} {f : J → I} {i j : J → Nat}, Refines e g f →
    Know g i → Know g j → (∀ x, i x<n (f x)) → (∀ x, j x<m (f x)) →
    RingKnow g (fun x => X (f x) (i x) (j x))

variable {X : I → Matrix} {n m : I → Nat}

theorem Entries.pull (h : Entries e n m X) (hf : Refines e g f) :
    Entries g (fun i => n (f i)) (fun i => m (f i)) (fun i => X (f i)) :=
  ⟨fun hg ha hb hc hd => h.get (hf.trans hg) ha hb hc hd⟩

theorem Entries.cast (h : Entries e n m X) {a c : I → Nat} (ha : ∀ i, a i=n i) (hc : ∀ i, c i=m i) :
    Entries e a c X := funext ha ▸ funext hc ▸ h

theorem Stripe.raw (h : Stripe e T z k r b q C)
    (hx : Entries e (fun i => q i*T.R^k i) (fun i => C i*z^k i*T.D^k i) X) :
    Values e (fun i => radix T z^k i)
      (fun i => T.rawInput z (k i) (X i) (r i) (b i))
      (fun i => steps (k i) (k i)) := by
  constructor
  intro J g f j hf hj hl
  have hg := h.pull hf
  have hb (i) := T.physical_bounds (k:=k (f i)) h.zpos (h.row (f i)) (h.lane (f i)) (hl i)
  apply (hg.first hj hl).ringLet
  intro v hv h₁
  apply ((hg.second hj hl).pull hv).ringLet
  intro u hu h₂
  exact (hx.get (hf.trans (hv.trans hu)) (h₁.pull hu) h₂
    (fun i => (hb i).1) (fun i => (hb i).2)).eval _

end RangeMode.AG
