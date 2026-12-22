module

public import RangeMode.AgUnitTile

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits Bulk

structure FixedTile {I : Type} (e : Env I) (T : Tile) : Prop where
  room : Room e
  R : Know e (fun _ => T.R)
  D : Know e (fun _ => T.D)
  M : Know e (fun _ => T.M)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {T : Tile} {p r s j n d : I → Nat} {X : I → Matrix}

theorem FixedTile.pull (h : FixedTile e T) (hf : Refines e g f) : FixedTile g T :=
  ⟨h.room.pull hf,h.R.pull hf,h.D.pull hf,h.M.pull hf⟩

theorem FixedTile.factorAt (h : FixedTile e T) (hp : Know e p) (hr : Know e r)
    (hs : Know e s) (hj : Know e j) :
    RingEval e (fun i => AG.factorAt T (p i) (r i) (s i) (j i)) j := by
  have u := ((hp.digitQuot h.M hj h.room).mod (h.M.eval _)).switch h.room
    (fun _ => Nat.mod_lt _ T.hm)
  have a := ((hr.digitQuot h.R hj h.room).mod (h.R.eval _)).switch h.room
    (fun _ => Nat.mod_lt _ T.hr)
  have b := ((hs.digitQuot h.D hj h.room).mod (h.D.eval _)).switch h.room
    (fun _ => Nat.mod_lt _ T.hd)
  exact ((u.zip a Prod.mk).zip b (fun t => weight T t.1 t.2)).int

theorem FixedTile.coeff (h : FixedTile e T) (hp : Know e p) (hr : Know e r)
    (hs : Know e s) (hj : Know e j) :
    RingEval e (fun i => coefficient T (p i) (r i) (s i) (j i))
      (fun i => steps (j i) (j i)) := by
  let acc := fun i k => residue (e.a i).w (coefficient T (p i) (r i) (s i) k)
  apply sweep (a:=acc) (t:=j) h.room hj
  · exact RingKnow.lit e 1
  intro J g f k hf hk hlt hm
  have hb : RingKnow g (fun i => coefficient T (p (f i)) (r (f i)) (s (f i)) (k i)) :=
    hm.congr (fun _ => by rw [hf.same])
  have ht := (h.pull hf).factorAt (hp.pull hf) (hr.pull hf) (hs.pull hf) hk
  apply Eval.congr ((hb.eval _).mul (ht.mono (fun i => Nat.le_of_lt (hlt i))))
  intro i
  rw [hf.same]; rfl

theorem line_bound {q v R a : Nat} (h : (q+1)*R≤v) (ha : a<R) :
    pair R q a<v := Nat.lt_of_lt_of_le (pair_lt (Nat.lt_succ_self _) ha) h

def rowCost (k m : Nat) := steps m (steps k k)

theorem FixedTile.linear (h : FixedTile e T) (hp : Know e p) (hr : Know e r)
    (hs : Know e s) (hj : Know e j) (hR : Know e (fun i => T.R^j i))
    (hD : Know e (fun i => T.D^j i)) (hx : Entries e n d X)
    (hn : Word e n) (hd : Word e d) (hw : Word e (fun i => T.R^j i*T.D^j i))
    (hb : ∀ i, p i<T.M^j i) (ha : ∀ i, (r i+1)*T.R^j i≤n i)
    (hc : ∀ i, (s i+1)*T.D^j i≤d i) :
    RingEval e (fun i => T.chain (j i) (p i) (X i) (r i) (s i))
      (fun i => rowCost (j i) (T.R^j i*T.D^j i)) := by
  have hc₁ : Values e (fun i => T.R^j i*T.D^j i)
      (fun i => colWeights T (p i) (j i)) (fun i => steps (j i) (j i)) :=
    ⟨fun hf hy _ => (h.pull hf).coeff (hp.pull hf) (hy.div (hD.pull hf))
      (hy.mod (hD.pull hf)) (hj.pull hf)⟩
  have hx₁ : Values e (fun i => T.R^j i*T.D^j i)
      (fun i => sliceAt T (X i) (r i) (s i) (j i)) (fun i => steps (j i) (j i)) := by
    constructor
    intro J g f k hf hk hlt
    have hu i := line_bound (ha (f i))
      ((Nat.div_lt_iff_lt_mul (Nat.pow_pos T.hd)).mpr (hlt i))
    have hv i := line_bound (hc (f i)) (Nat.mod_lt (k i) (Nat.pow_pos T.hd))
    have u := (hr.pull hf).pair (hk.div (hD.pull hf)) (hR.pull hf)
      ((hn.pull hf).le (fun i => Nat.le_of_lt (hu i)))
    have v := (hs.pull hf).pair (hk.mod (hD.pull hf)) (hD.pull hf)
      ((hd.pull hf).le (fun i => Nat.le_of_lt (hv i)))
    exact (hx.get hf u v hu hv).eval _
  exact (Values.dot hx₁ hc₁ h.room (hR.mul hD hw)).congr
    (fun i => (unpack_step _ (hb i) _ _ _).symm)

end RangeMode.AG
