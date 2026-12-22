module

public import RangeMode.AgBinInput

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {S : I → Deep.Mask} {X : I → Tape} {l : I → Items}
  {j k t u : I → Nat} {n m : Nat} {w : I → Thin.Mem} {b : I → Bool}

theorem Eval.raiseZ (h : Eval e k (fun i => (a i).Z^n)) (hm : n≤m) :
    Eval e k (fun i => (a i).Z^m) := h.mono (fun _ => (a _).power hm)

theorem Test.raiseZ (h : Test e b (fun i => (a i).Z^n)) (hm : n≤m) :
    Test e b (fun i => (a i).Z^m) := h.bit.raiseZ hm

theorem Writes.raiseZ (h : Writes e k w (fun i => (a i).Z^n) t) (hm : n≤m) :
    Writes e k w (fun i => (a i).Z^m) t := h.mono (fun _ => (a _).power hm)

theorem oneZ (a : Band.Params) : a.Z≤a.Z^1 := Nat.le_of_eq (Nat.pow_one _).symm

structure ItemData (e : Env I) (a : I → Band.Params) (l : I → Items) : Prop
    extends Scalars e a where
  short : ∀ i, (a i).bins.small (l i)
  limit : ∀ i k, (l i).token k<(a i).Z^3
  length : Eval e (fun i => (l i).n) (fun i => (a i).Z^5)
  get : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat},
    Refines e g f → Know g k →
    Eval g (fun i => (l (f i)).key (k i)) (fun i => (a (f i)).Z^7) ∧
    Eval g (fun i => (l (f i)).token (k i)) (fun i => (a (f i)).Z^7)

theorem ItemData.pull (h : ItemData e a l) (hf : Refines e g f) :
    ItemData g (fun i => a (f i)) (fun i => l (f i)) :=
  ⟨h.toScalars.pull hf,fun _ => h.short _,fun _ => h.limit _,h.length.pull hf,
    fun hu => h.get (hf.trans hu)⟩

theorem BinInput.items (h : BinInput e a S X) (hj : Know e j) (hi : ∀ i, j i<(a i).bins.groups) :
    ItemData e a (fun i => (a i).bins.bins (S i) (X i) (j i)) :=
  ⟨h.toScalars,fun _ => bin_small ..,fun _ _ => bin_token ..,h.length hj hi,fun hf hk =>
    ⟨(h.pull hf).key (hj.pull hf) (fun _ => hi _) hk,
      (h.pull hf).token (hj.pull hf) (fun _ => hi _) hk⟩⟩

theorem ItemData.key (h : ItemData e a l) (hk : Know e k) :
    Eval e (fun i => (l i).key (k i)) (fun i => (a i).Z^7) :=
  (h.get (Refines.refl e) hk).1

theorem ItemData.token (h : ItemData e a l) (hk : Know e k) :
    Eval e (fun i => (l i).token (k i)) (fun i => (a i).Z^7) :=
  (h.get (Refines.refl e) hk).2

theorem ItemData.nZ (h : ItemData e a l) (i : I) : (l i).n≤(a i).Z :=
  Nat.le_trans (h.short i).1 (Nat.le_of_lt (bin_width _))

theorem ItemData.level (h : ItemData e a l) :
    Eval e (fun i => (a i).bins.e (l i).n) (fun i => (a i).Z^5) := by
  have hm i := Nat.le_trans (Nat.log2_le_self (l i).n) (h.nZ i)
  have hp := h.length.logSteps h.room h.Z (h.nat (fun _ => ZN _)) hm
    (fun _ => Nat.le_self_pow (by decide) _)
  apply hp.letVal
  intro g hf hl
  have hs := h.pull hf
  have hb := hl.add hs.room.one (hs.broad (fun i => by
    have := hm i; have := ZN (a i); have := N16 (a i); simp only [id]; omega))
  exact (hs.r.max (hb.sub hs.r)).eval _

end RangeMode.AG
