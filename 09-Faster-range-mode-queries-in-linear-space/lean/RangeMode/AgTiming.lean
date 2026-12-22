module

public import RangeMode.AgProductSize

@[expose] public section

namespace RangeMode.AG
open Bulk Packet

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {H : I → Index} {q x y : I → Nat}

theorem Know.constantMul (hx : Know e x) (m : Nat)
    (hw : Word e (fun i => m*x i)) :
    Know e (fun i => m*x i) := by
  apply Know.congr ((RingKnow.litNat e m).mul hx.residueNat)
  intro i
  dsimp only
  rw [←Int.natCast_mul,residue_nat,Nat.mod_eq_of_lt (hw i)]

theorem Scalars.logWord (s : Scalars e a) (h : ∀ i, x i ≤ (a i).L) : Word e x :=
  s.nat (fun i => Nat.le_trans (h i) (Nat.le_of_lt Nat.lt_two_pow_self))

theorem Scalars.square (s : Scalars e a) (h : ∀ i, x i ≤ (a i).N^2) : Word e x :=
  s.word (fun i => Nat.lt_of_le_of_lt (h i) (limbs (by decide)))

structure Timing (e : Env I) (a : I → Band.Params) : Prop extends Scalars e a where
  fixed : ∃ c, ∀ i, (a i).c=c

theorem Timing.pull (h : Timing e a) (hf : Refines e g f) :
    Timing g (fun i => a (f i)) := by
  obtain ⟨c,hc⟩ := h.fixed
  exact ⟨h.toScalars.pull hf,c,fun _ => hc _⟩

theorem Timing.times (h : Timing e a) (F : Core → Nat)
    (hx : Know e x) (hw : Word e (fun i => F (a i).c*x i)) :
    Know e (fun i => F (a i).c*x i) := by
  obtain ⟨c,hc⟩ := h.fixed
  simp only [hc] at hw ⊢
  exact hx.constantMul _ hw

theorem Timing.fixedNat (h : Timing e a) (F : Core → Nat)
    (hw : Word e (fun i => F (a i).c)) : Know e (fun i => F (a i).c) := by
  obtain ⟨c,hc⟩ := h.fixed
  simp only [hc] at hw ⊢
  exact Know.lit _ hw

theorem Timing.period (h : Timing e a) : Know e (fun i => periods (a i)) :=
  (h.q.min h.toScalars.inner).div (h.fixedNat Core.unit (h.logWord (fun _ => unit_small _)))

theorem Timing.K (h : Timing e a) : Know e (fun i => (a i).H.k) :=
  h.times (fun c => 8*c.G) h.period (h.logWord (fun i =>
    Nat.le_trans (k_small (a i)) (Nat.le_add_right ..)))

theorem Timing.depth (h : Timing e a) : Know e (fun i => (a i).H.depth) :=
  h.times Core.h h.K (h.logWord (fun i =>
    Nat.le_trans (depth_small (a i)) (inner_small _)))

theorem shared_small (A : Band.Params) : A.H.s ≤ A.H.depth := by
  change A.c.GJ (periods A) ≤ A.c.depth (periods A)
  rw [Core.depth_eq]; omega

theorem Timing.shared (h : Timing e a) : Know e (fun i => (a i).H.s) :=
  h.times Core.G h.K (h.logWord (fun i => Nat.le_trans (shared_small (a i))
    (Nat.le_trans (depth_small _) (inner_small _))))

theorem Timing.z (h : Timing e a) : Know e (fun i => (a i).H.z) :=
  h.pow (h.toScalars.inner.sub h.depth) (fun i => by
    have := inner_small (a i); simp only [innerSize] at this ⊢; omega)

theorem Timing.sidePower (h : Timing e a) (F : Core → Nat) (hf : ∀ c, F c≤c.x+c.y) :
    Know e (fun i => 2^((a i).q-F (a i).c*(a i).H.depth)) := by
  have hw : Word e (fun i => F (a i).c*(a i).H.depth) :=
    h.logWord (fun i => Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hf _)))
      (Nat.le_trans (h_depth _) (inner_small _)))
  exact h.pow (h.q.sub (h.times F h.depth hw)) (fun i => by unfold Band.Params.L; omega)

theorem Timing.rows (h : Timing e a) : Know e (fun i => (a i).H.r) :=
  h.sidePower Core.x (fun _ => Nat.le_add_right ..)

theorem Timing.cols (h : Timing e a) : Know e (fun i => (a i).H.c) :=
  h.sidePower Core.y (fun _ => Nat.le_add_left ..)

theorem Timing.sharing (h : Timing e a) (F : Core → Nat) (hF : ∀ c, F c≤c.x+c.y) :
    Know e (fun i => 2^((a i).c.beta (F (a i).c)*periods (a i))) := by
  have he (i) : (a i).c.beta (F (a i).c)*periods (a i) ≤ (a i).L := by
    apply Nat.le_trans (Core.exp_bound (hF _) _)
    have hu := Nat.le_trans (depth_small (a i)) (inner_small _)
    change (a i).c.depth (periods (a i)) ≤ _ at hu
    rw [Core.depth_eq] at hu
    omega
  exact h.pow (h.times (fun c => c.beta (F c)) h.period (h.logWord he)) (fun i => by
    have := he i; omega)

theorem Timing.Gpower (h : Timing e a) (hx : Know e x) (hxk : ∀ i, x i≤(a i).H.k) :
    Know e (fun i => (2^(16*(a i).c.G))^x i) := by
  have he (i) : 16*(a i).c.G*x i ≤ (a i).L := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (hxk i))
    apply Nat.le_trans _ (Nat.le_trans (depth_small (a i)) (inner_small _))
    change _ ≤ 256*(a i).c.G*(a i).H.k
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  apply (h.pow (h.times (fun c => 16*c.G) hx (h.logWord he)) (fun i => by
    have := he i; omega)).congr
  intro i; rw [Nat.pow_mul]

def widthExp (a : Band.Params) (F : Core → Nat) :=
  a.c.beta (F a.c)*a.c.M*a.H.k

theorem Timing.widthExp (h : Timing e a) (F : Core → Nat)
    (hf : ∀ c : Core, c.beta (F c) ≤ c.beta c.x + c.beta c.y) :
    Know e (fun i => AG.widthExp (a i) F) := by
  apply h.times (fun c => c.beta (F c)*c.M) h.K
  apply h.logWord
  intro i
  apply Nat.le_trans _ (Nat.le_trans (period_bound (a i)) (inner_small _))
  exact Nat.le_trans (Nat.le_add_left ..) (Core.enough (hf _) _)

theorem Timing.chunks (h : Timing e a) (F : Core → Nat)
    (hf : ∀ c : Core, c.beta (F c) ≤ c.beta c.x + c.beta c.y) :
    Know e (fun i => 2^(innerSize (a i)-(a i).H.depth-AG.widthExp (a i) F)) :=
  h.pow ((h.toScalars.inner.sub h.depth).sub (h.widthExp F hf)) (fun i => by
    have := inner_small (a i); simp only [innerSize] at this ⊢; omega)

theorem Timing.inputSize (h : Timing e a) :
    Know e (fun i => (a i).Q*(a i).d) :=
  h.Q.mul h.d (h.square (fun i => by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (a i).QN (Nat.le_trans (a i).dq (a i).QN)))

end RangeMode.AG
