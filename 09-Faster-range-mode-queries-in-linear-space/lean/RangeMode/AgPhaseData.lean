module

public import RangeMode.AgPoolValues

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)

theorem recordWidth_pos (a : Band.Params) : 0<recordWidth a :=
  Nat.lt_of_lt_of_le a.gp (Nat.le_add_left ..)

theorem count_pairs (a : Band.Params) : recordCount a≤pairCount a := by
  have hh := Nat.le_trans (factorZ a (Nat.le_of_eq (Nat.pow_one _).symm))
    (powG a (by decide))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (width_G _))
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right a.G (by have := w_Z a; omega)

theorem width_count (a : Band.Params) : recordWidth a≤recordCount a :=
  Nat.le_mul_of_pos_left _ a.wp

theorem pair_W (a : Band.Params) : pairCount a≤a.W := by
  simpa using pair_budget a (k:=0) (by decide)

theorem pair_NN (a : Band.Params) : pairCount a≤a.N^2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul (G_N _) (G_N _)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Pool} {x n : I → Nat}

structure PhaseData (e : Env I) (a : I → Band.Params) (p : I → Pool) : Prop
    extends PoolValues e a p where
  eligible : ∀ {J : Type} {g : Env J} {f : J → I} {x : J → Nat},
    Refines e g f → Know g x → (∀ i, x i<(p (f i)).G) →
    Bits g (fun i => (p (f i)).G) (fun i => (p (f i)).E (x i))

theorem PhaseData.pull (h : PhaseData e a p) (hf : Refines e g f) :
    PhaseData g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toPoolValues.pull hf,fun hu => h.eligible (hf.trans hu)⟩

theorem PhaseData.gain (h : PhaseData e a p) (u : Picks e a p n) (hn : ∀ i, n i≤(a i).w)
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) :
    GainRow e a (fun i => (p i).test ((p i).step (n i)) (x i)) := by
  refine ⟨h.toScalars,h.widthG,h.dsize,h.depth,h.eligible (Refines.refl _) hx hi,
    fun i _ _ hb _ => h.valid _ _ _ _ (hi i) hb,?_⟩
  intro J g f k b hf hk _ hb hl
  have ht := (h.eligible (Refines.refl e) hx hi).get hf hb hl
  exact ⟨(ht.atTime _).and ((h.pull hf).live (u.pull hf) (fun _ => hn _) (hx.pull hf) (fun _ => hi _) hb hl hk),
    (h.value hf (hx.pull hf) (fun _ => hi _) hb hl hk).mono
      (fun _ => Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm) ((a _).power (by decide)))⟩

theorem PhaseData.marks (h : PhaseData e a p) (u : Picks e a p n) (hn : ∀ i, n i≤(a i).w) :
    Writes e (fun i => (p i).G*(p i).G) (fun i => marksTape (p i) (n i))
      (fun i => graphBill (a i) 9) (fun i => 11*(p i).G) := by
  refine (Writes.times (w:=fun i x => niceTape ((p i).test ((p i).step (n i)) x))
    (t:=fun i => niceWork (a i)) h.columns
    (fun i => Nat.lt_of_lt_of_le (a i).gp (G_nice _)) ?_).mono ?_
  · intro J g f x hf hx hi
    exact ((h.pull hf).gain (u.pull hf) (fun _ => hn _) hx hi).write
  intro i; rw [h.widthG,nice_time]; exact Nat.le_refl _

end RangeMode.AG
