module

public import RangeMode.AgBinBounds

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe Digits

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {S : I → Deep.Mask} {X : I → Tape} {j k : I → Nat}

structure BinInput (e : Env I) (a : I → Band.Params) (S : I → Deep.Mask) (X : I → Tape) : Prop
    extends Scalars e a where
  marks : Scans e a (fun i => (a i).bins.span) S 3
  val : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat},
    Refines e g f → Know g k → (∀ i, k i≤(a (f i)).bins.span) →
    Eval g (fun i => X (f i) (k i)) (fun i => (a (f i)).Z^3)

theorem BinInput.pull (h : BinInput e a S X) (hf : Refines e g f) :
    BinInput g (fun i => a (f i)) (fun i => S (f i)) (fun i => X (f i)) :=
  ⟨h.toScalars.pull hf,h.marks.pull hf,fun hu => h.val (hf.trans hu)⟩

theorem BinInput.part (h : BinInput e a S X)
    (hj : Know e j) (hi : ∀ i, j i<(a i).bins.groups) :
    Scans e a (fun i => (a i).bins.width) (fun i => (a i).bins.part (S i) (j i)) 3 := by
  constructor
  intro J g f k hf hk hl
  have hh i : j (f i)*(a (f i)).bins.width+k i<(a (f i)).bins.span :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hl i) _) (bin_block (hi _))
  exact h.marks.test hf (((h.binStart hj hi).pull hf).add hk
    ((h.toScalars.pull hf).word (fun i => Nat.lt_trans (hh i) (bin_span _)))) hh

theorem BinInput.length (h : BinInput e a S X)
    (hj : Know e j) (hi : ∀ i, j i<(a i).bins.groups) :
    Eval e (fun i => ((a i).bins.bins (S i) (X i) (j i)).n) (fun i => (a i).Z^5) :=
  (h.part hj hi).count h.toScalars (fun _ => Nat.le_of_lt (bin_width _)) h.binWidth
    (fun _ => Nat.le_refl _)

theorem BinInput.slot (h : BinInput e a S X)
    (hj : Know e j) (hi : ∀ i, j i<(a i).bins.groups) (hk : Know e k) :
    Eval e (fun i => (a i).bins.slot (S i) (j i) (k i)) (fun i => (a i).Z^7) :=
  (h.part hj hi).nth h.toScalars (fun _ => Nat.le_of_lt (bin_width _)) h.binWidth
    (fun _ => width_positive _) hk

theorem BinInput.key (h : BinInput e a S X)
    (hj : Know e j) (hi : ∀ i, j i<(a i).bins.groups) (hk : Know e k) :
    Eval e (fun i => ((a i).bins.bins (S i) (X i) (j i)).key (k i)) (fun i => (a i).Z^7) :=
  ((h.binStart hj hi).eval _).add (h.slot hj hi hk)
    (h.word (fun i => bin_place _ (S i) (hi i) (k i)))

theorem BinInput.token (h : BinInput e a S X)
    (hj : Know e j) (hi : ∀ i, j i<(a i).bins.groups) (hk : Know e k) :
    Eval e (fun i => ((a i).bins.bins (S i) (X i) (j i)).token (k i)) (fun i => (a i).Z^7) := by
  have hq i := Nat.le_trans (Nat.le_of_lt (bin_token (a i) (S i) (X i) (j i) (k i)))
    (powerN _ (by decide))
  have hr i : (a i).bins.slot (S i) (j i) (k i)*(a i).bins.base≤(a i).N :=
    Nat.le_trans (Nat.le_add_right ..) (hq i)
  apply (h.key hj hi hk).letVal
  intro g hf hv
  have hu := (h.val hf hv (fun i => place_span (hi i) (S i) _)).mono
    (s:=fun i => (a i).Z^7) (fun _ => (a _).power (by decide))
  have hm := (h.binBase.pull hf).eval (fun i => (a i).Z^7)
  exact (((h.slot hj hi hk).pull hf).mul hm ((h.nat hr).pull hf)).add
    (hu.mod hm) ((h.nat hq).pull hf)

end RangeMode.AG
