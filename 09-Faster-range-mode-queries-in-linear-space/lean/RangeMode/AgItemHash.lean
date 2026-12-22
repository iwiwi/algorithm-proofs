module

public import RangeMode.AgLocalShape

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Meet.Shape} {l m : I → Items} {s k j x : I → Nat}

structure Seeded (e : Env I) (a : I → Band.Params) (p : I → Meet.Shape) (s : I → Nat) :
    Prop extends LocalShape e a p where
  seed : Know e s
  valid : ∀ i, s i<(a i).bins.seeds

theorem Seeded.pull (h : Seeded e a p s) (hf : Refines e g f) :
    Seeded g (fun i => a (f i)) (fun i => p (f i)) (fun i => s (f i)) :=
  ⟨h.toLocalShape.pull hf,h.seed.pull hf,fun _ => h.valid _⟩

theorem Seeded.hash (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r) (hk : Know e k) :
    Eval e (fun i => (p i).val (s i) (l i).token (j i) (k i)) (fun i => (a i).Z^7) := by
  apply (u.token hk).letVal
  intro g hf ht
  have b := h.pull hf
  exact (b.hashAt b.hashBits b.bL (b.hashWidth (hj.pull hf) hi) b.seed
    (fun i => Nat.le_trans (Nat.le_of_lt (h.valid i)) (seed_N _)) ht
    (fun i => Nat.le_trans (Nat.le_of_lt (u.limit i (k i))) (Nat.le_trans
      (powerN _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide))))).eval _

theorem Seeded.find (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r) (hx : Know e x) :
    Test e (fun i => (l i).find (p i) (s i) (j i) (x i)) (fun i => (a i).Z^9) := by
  apply (u.length.raiseZ (by decide : 5≤9)).letVal
  intro g hf hn
  refine (Test.every (b:=fun i k => !decide ((p i).val (s i) (l i).token (j i) k=x i))
    (t:=fun i => (a i).Z^7) (h.room.pull hf) hn ?_).neg (h.room.pull hf) |>.congr ?_ |>.mono ?_
  · intro J r f k hr hk _
    have hh := hf.trans hr
    have hp := h.pull hh
    exact (Test.eq hp.room (hp.hash (u.pull hh) (hj.pull hh) (fun _ => hi _) hk)
      ((hx.pull hh).eval _)).neg hp.room
  · intro i; apply Bool.eq_iff_iff.mpr; simp [every,Items.find,Items.someAt]
  exact fun i => step_by _ (Nat.le_trans (u.nZ i) (oneZ _)) (Nat.le_refl _)

theorem Seeded.collision (h : Seeded e a p s) (u : ItemData e a l) (v : ItemData e a m)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r) (hk : Know e k) :
    Test e (fun i => (m i).find (p i) (s i) (j i) ((p i).val (s i) (l i).token (j i) (k i)))
      (fun i => (a i).Z^9) := by
  apply ((h.hash u hj hi hk).raiseZ (by decide : 7≤9)).letVal
  intro g hf hx
  exact (h.pull hf).find (v.pull hf) (hj.pull hf) hi hx

theorem Seeded.hits (h : Seeded e a p s) (u : ItemData e a l) (v : ItemData e a m)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r) :
    Eval e (fun i => (l i).hits (m i) (p i) (s i) (j i)) (fun i => (a i).Z^11) := by
  apply (u.length.raiseZ (by decide : 5≤11)).letVal
  intro g hf hn
  refine (countBits (t:=fun i => (a i).Z^9) (h.room.pull hf) hn
    ((u.nat (fun i => Nat.le_trans (u.nZ i) (ZN _))).pull hf) ?_).mono
      (fun i => step_by _ (Nat.le_trans (u.nZ i) (oneZ _)) (Nat.le_refl _))
  intro J r f k hr hk _
  have hh := hf.trans hr
  exact (h.pull hh).collision (u.pull hh) (v.pull hh) (hj.pull hh) (fun _ => hi _) hk

end RangeMode.AG
