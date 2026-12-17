module

public import Sorting.Insertion

@[expose] public section

/-!
# Exact simulation of continuous comparisons

A hidden coordinate is represented by its integer gap, with positive
infinitesimals in the order of the permutation. A threshold reads the
integer exactly. Comparing two items uses the real order, even inside one
gap. Stability for a finite tree is proved using right limits. The open
right endpoint is retained, so this argument composes for arbitrarily
many rounds without accumulating perturbation errors.
-/

namespace Sorting
noncomputable section
open Filter Topology

variable {Q R A : Type}

namespace Tree

/-- Replace a test by either a constant or a test of another kind. -/
def compile (g : Q → Bool ⊕ R) : Tree Q A → Tree R A
  | .leaf a => .leaf a
  | .ask q l r =>
    match g q with
    | .inl b => if b then l.compile g else r.compile g
    | .inr p => .ask p (l.compile g) (r.compile g)

theorem compile_spec (g : Q → Bool ⊕ R) (f : R → Bool) (u : Q → Bool)
    (h : ∀ q, Sum.elim id f (g q) = u q) (t : Tree Q A) :
    (t.compile g).run f = t.run u ∧ (t.compile g).depth f ≤ t.depth u := by
  induction t with
  | leaf => exact ⟨rfl,le_rfl⟩
  | ask q l r hl hr =>
    simp only [compile, run, depth, ← h q]
    cases g q with
    | inl b =>
      cases b
      · exact ⟨hr.1, Nat.le_succ_of_le hr.2⟩
      · exact ⟨hl.1, Nat.le_succ_of_le hl.2⟩
    | inr p =>
      change ((if f p then run f (compile g l) else run f (compile g r)) = (if f p then run u l else run u r)) ∧
        (if f p then depth f (compile g l) else depth f (compile g r)) + 1 ≤
        (if f p then depth u l else depth u r) + 1
      split
      · exact ⟨hl.1,Nat.succ_le_succ hl.2⟩
      · exact ⟨hr.1,Nat.succ_le_succ hr.2⟩
end Tree

variable {n : ℕ} {s g : Finset (Fin n)} {P : Promise n}

/-- A branch continuation can use the returned value. Its construction
receives no further information about the hidden order. -/
theorem CanSort.step (t : Tree (Pair n) A) (c : A → ℝ) {b : ℝ}
    (h : ∀ r, P r → (t.depth (answer r) : ℝ) + c (t.run (answer r)) ≤ b)
    (cont : ∀ a, CanSort (fun r => P r ∧ t.run (answer r) = a) (c a)) : CanSort P b := by
  unfold CanSort at cont
  choose k hk using cont
  refine ⟨t.bind k, fun r hr => ?_⟩
  rw [Tree.run_bind, Tree.depth_bind, Nat.cast_add]
  have hv := hk _ r ⟨hr,rfl⟩
  exact ⟨hv.1,(add_le_add_right hv.2 _).trans (h r hr)⟩

/-- Every comparison with a real threshold on the gap index is either
constant on the promise or a single legal item comparison. -/
theorem compile_cut {x : Fin n} (hs : Known P s) (hx : x ∉ s) (t : ℝ) :
    ∃ q : Bool ⊕ Pair n, ∀ r, P r →
      Sum.elim id (answer r) q = decide ((gap s x r : ℝ) < t) := by
  by_cases h : ∃ r, P r
  · obtain ⟨r₀,h₀⟩ := h
    cases hk : ⌈t⌉₊ with
    | zero =>
      refine ⟨.inl false,fun r _ => ?_⟩
      simp [← Nat.lt_ceil,hk]
    | succ k =>
      rcases lt_or_ge k s.card with hm|hm
      · obtain ⟨y,hy,he⟩ := gap_surj s r₀ k hm
        have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
        refine ⟨.inr ⟨x,y,hxy⟩,fun r hr => ?_⟩
        have hne := r.injective.ne hxy
        have ha : r y < r x ↔ k < gap s x r := by
          rw [← gap_lt_iff hy,hs.gap_eq hr h₀ hy,he]
        rw [Sum.elim_inr,answer,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
        rw [← Nat.lt_ceil,hk]
        rw [← not_le,le_iff_lt_or_eq,ha,eq_comm (a := r y)]
        simp [hne]
      · refine ⟨.inl true,fun r _ => ?_⟩
        have ht : (gap s x r : ℝ) < t := Nat.lt_ceil.mp (by
          rw [hk]
          exact Nat.lt_succ_of_le ((gap_le_card _ _ _).trans hm))
        simp [ht]
  · exact ⟨.inl false,fun r hr => (h ⟨r,hr⟩).elim⟩

/-- Tests on a set of real coordinates. -/
inductive Test (I : Type) where
  | cut : I → ℝ → Test I
  | cmp : (i j : I) → i ≠ j → Test I

variable {I : Type}

def realAnswer (f : I → ℝ) : Test I → Bool
  | .cut i q => decide (f i < q)
  | .cmp i j _ => decide (f i < f j)

def rankedAnswer (w : I → ℝ) (v : I → ℕ) : Test I → Bool
  | .cut i q => decide (w i < q)
  | .cmp i j _ => decide (v i < v j)

/-- Only strict, tie-free paths are required of the continuous algorithm. -/
def Generic (f : I → ℝ) : Tree (Test I) A → Prop
  | .leaf _ => True
  | .ask q l r =>
    (match q with
      | .cut i t => f i ≠ t
      | .cmp _ _ _ => True) ∧
    (if realAnswer f q then Generic f l else Generic f r)

def perturb (w : I → ℝ) (v : I → ℕ) (d : ℝ) (i : I) : ℝ :=
  w i + d * (v i + 1 : ℝ)

theorem perturb_lim (w : I → ℝ) (v : I → ℕ) (i : I) :
    Tendsto (fun d => perturb w v d i) (𝓝[>] 0) (𝓝 (w i)) := by
  have hz : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [perturb, zero_mul, add_zero] using
    (tendsto_const_nhds (x := w i)).add (hz.mul (tendsto_const_nhds (x := (v i+1:ℝ))))

theorem perturb_gt (w : I → ℝ) (v : I → ℕ) {d : ℝ} (hd : 0 < d) (i : I) :
    w i < perturb w v d i := by
  unfold perturb
  exact lt_add_of_pos_right _ (by positivity)

theorem perturb_lt {w : I → ℝ} {v : I → ℕ} (hm : ∀ i j, v i < v j → w i ≤ w j)
    {d : ℝ} (hd : 0 < d) {i j : I} (h : v i < v j) :
    perturb w v d i < perturb w v d j := by
  have hh : (v i:ℝ) < v j := by exact_mod_cast h
  exact add_lt_add_of_le_of_lt (hm i j h) (mul_lt_mul_of_pos_left (by linarith) hd)

theorem stable {w : I → ℝ} {v : I → ℕ} (hv : Function.Injective v)
    (hm : ∀ i j, v i < v j → w i ≤ w j) (t : Tree (Test I) A) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Generic (perturb w v d) t ∧
      t.run (realAnswer (perturb w v d)) = t.run (rankedAnswer w v) ∧
      t.depth (realAnswer (perturb w v d)) = t.depth (rankedAnswer w v) := by
  induction t with
  | leaf => exact Eventually.of_forall (fun _ => ⟨trivial,rfl,rfl⟩)
  | ask q l r hl hr =>
    have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := eventually_mem_nhdsWithin
    cases q with
    | cut i q =>
      by_cases h : w i < q
      · filter_upwards [hl, (perturb_lim w v i).eventually_lt_const h] with d hd' hq
        simpa only [Generic,Tree.run,Tree.depth,realAnswer,rankedAnswer, hq.ne,hq,h,
          decide_true,ite_true,true_and,ne_eq,not_false_eq_true,Nat.add_right_cancel_iff] using hd'
      · filter_upwards [hr,hd] with d hd' hd
        have hq := (not_lt.mp h).trans_lt (perturb_gt w v hd i)
        simpa only [Generic,Tree.run,Tree.depth,realAnswer,rankedAnswer, hq.ne',h,
          not_lt.mpr hq.le,decide_false,Bool.false_eq_true,ite_false,true_and,ne_eq,not_false_eq_true,Nat.add_right_cancel_iff] using hd'
    | cmp i j hij =>
      rcases lt_or_gt_of_ne (hv.ne hij) with h|h
      · filter_upwards [hl,hd] with d hd' hd
        simpa only [Generic,Tree.run,Tree.depth,realAnswer,rankedAnswer, h,perturb_lt hm hd h,
          decide_true,ite_true,true_and,ne_eq,not_false_eq_true,Nat.add_right_cancel_iff] using hd'
      · filter_upwards [hr,hd] with d hd' hd
        simpa only [Generic,Tree.run,Tree.depth,realAnswer,rankedAnswer,not_lt.mpr h.le,
          not_lt.mpr (perturb_lt hm hd h).le,decide_false,Bool.false_eq_true,ite_false,true_and,ne_eq,not_false_eq_true,Nat.add_right_cancel_iff] using hd'

end
end Sorting
