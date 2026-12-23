module

public import Convolution.Fixed.Mass
public import Convolution.Rate.Envelope

@[expose] public section
set_option autoImplicit false

/-!
Choose weights by scanning residues once per factor of L. The minimizer
of the uncorrected mass also minimizes the contribution from moving rows.
Apply the root bound before expanding any of the joins.
-/

namespace MSSC.Frame

def pick (a : Frame) (L : Nat) (W : Weights) (p : Nat) :=
  select (List.range p) 0 (fun t => a.score (L*p) (bump W L t))

def update (a : Frame) (L : Nat) (W : Weights) (p : Nat) :=
  bump W L (a.pick L W p)

def weigh (a : Frame) : List Nat → Weights
  | [] => List.replicate a.m 0
  | p :: l => a.update l.prod (a.weigh l) p

variable {a : Frame} {L p : Nat} {W : Weights} {l : List Nat}

@[simp] theorem weigh_length (a : Frame) (l : List Nat) : (a.weigh l).length = a.m := by
  induction l <;> simp [weigh,update, *]

theorem pick_lt (a : Frame) (L : Nat) (W : Weights) (hp : 0 < p) :
    a.pick L W p < p :=
  List.mem_range.mp (select_spec (by simpa : 0 < (List.range p).length)
    0 (fun t => a.score (L*p) (bump W L t))).1

theorem step_shrink (hp : Prime p) (hl : 0 < L) (hw : W.length = a.m)
    (v : Mask) (u : Pair) {r : Pair} (hr : r ∈ rows a.m) :
    mass (List.range p) (fun t => a.activeTerm (L*p) (bump W L t) v u r) ≤
      a.m * a.activeTerm L W v u r := by
  by_cases he : flip (a.D v) r = r
  · simp [activeTerm,he]
  have ne : r.1 ≠ (flip (a.D v) r).1 := fun eq => he (Prod.ext eq.symm rfl)
  by_cases hg : (keepLeft a.q.plan.A a.q.plan.B (imageL (a.D v) r) && broad a.q.plan.B r) = true
  · simp only [activeTerm,he,↓reduceIte,term,passed,hg]
    have ha := (row_lengths hr).1.trans hw.symm
    have hb := (row_lengths (flip_mem (a.dim v) hr)).1.trans hw.symm
    exact Nat.le_trans (phase_shrink hp hl ha hb ne _) (Nat.le_of_eq (by rw [hw]))
  · simp [activeTerm,he,term,hg]

theorem sum_shrink (hp : Prime p) (hl : 0 < L) (hw : W.length = a.m) :
    mass (List.range p) (fun t => a.moving (L*p) (bump W L t)) ≤
      a.m * a.moving L W := by
  unfold moving
  rw [mass_swap,← mass_mul_left]
  apply mass_le
  intro v _
  rw [mass_swap,← mass_mul_left]
  apply mass_le
  intro u _
  rw [mass_swap,← mass_mul_left]
  exact mass_le fun r hr => step_shrink hp hl hw v u hr

theorem update_shrink (hp : Prime p) (hl : 0 < L) (hw : W.length = a.m) :
    p * a.moving (L*p) (a.update L W p) ≤ a.m * a.moving L W := by
  apply Nat.le_trans _ (sum_shrink hp hl hw)
  conv => lhs; lhs; rw [← (show (List.range p).length = p from List.length_range)]
  rw [← mass_const]
  apply mass_le
  intro t ht
  have h := (select_spec (by simpa using hp.pos : 0 < (List.range p).length)
    0 (fun t => a.score (L*p) (bump W L t))).2 t ht
  change a.score (L*p) (a.update L W p) ≤ _ at h
  rw [score_split,score_split] at h
  omega

theorem weigh_shrink (hl : a.q.legal a.k l) :
    l.prod * a.moving l.prod (a.weigh l) ≤
      a.m^l.length * a.moving 1 (a.weigh []) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hg : a.q.legal a.k l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hp := hl.prime p (List.mem_cons_self ..)
    rw [List.prod_cons,Nat.mul_comm p l.prod,weigh,Nat.mul_assoc,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (update_shrink hp hg.pos (a.weigh_length l)))
    rw [Nat.mul_left_comm,Nat.mul_comm (a.m^_),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih hg)

theorem weigh_bound (hk : a.k = a.q.plan.k) (hi : a.i ≤ steps) (hl : a.q.legal a.k l) (he : l.length = a.i) :
    a.moving l.prod (a.weigh l) ≤ ((a.m+1)*a.m^a.i) * SplitPlan.budget a.q.plan := by
  have h₁ : 2^a.e ≤ l.prod := by
    rw [e,Nat.min_eq_right (blocks_fit hi),← he]
    exact hl.lower
  have h₂ : a.moving 1 (a.weigh []) ≤ (a.m+1) * SplitPlan.budget a.q.plan * 2^a.e := by
    apply Nat.le_of_mul_le_mul_right _ a.weight_pos
    apply Nat.le_trans (moving_le ..)
    rw [volume,suffixes,hk,chosen_card]
    exact a.q.plan.moving a.e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^a.e from Nat.pow_pos (by decide))
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₁)
  apply Nat.le_trans (weigh_shrink (a := a) hl)
  rw [he]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
  exact Nat.le_of_eq (by ac_rfl)

end MSSC.Frame
