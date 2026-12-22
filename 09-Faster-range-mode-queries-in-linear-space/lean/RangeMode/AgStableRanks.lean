module

public import RangeMode.AgDenseProducts

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Concrete (Before)
open Thin Probe

theorem signed_sort {a : Band.Params} {v : VectorI} (hv : ∀ i, narrow a (v i))
    (n : Nat) :
    sortedIdx n (fun i => bias a (v i)) (orderDepth a)=Dense.sorted n v := by
  let k := fun i => bias a (v i)
  have he : compareKey k = (fun i j => decide (v i≤v j)) := by
    funext i j; simp only [compareKey,k,bias_le (hv i) (hv j)]
  have hk : ∀ i<n, k i<2^orderDepth a := by
    intro i _
    rw [order_limit]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (bias_ok (hv i)) (by omega : 8*a.N≤10*a.N)) (tenN a)
  rw [stable_eq k List.pairwise_lt_range (sorted_perm ..) (sorted_before hk),he]; rfl

theorem indexed_lt {xs : List Nat} {k : Tape} (hp : xs.Pairwise (Before k))
    {r j : Nat} (hr : r<xs.length) (hj : j<xs.length) :
    r<j ↔ Before k (nth xs r) (nth xs j) := by
  simp only [nth,List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hj,Option.getD_some]
  refine ⟨List.pairwise_iff_getElem.mp hp _ _ hr hj,?_⟩
  intro h
  rcases Nat.lt_trichotomy r j with ht|ht|ht
  · exact ht
  · subst r; unfold Before at h; omega
  have hh := List.pairwise_iff_getElem.mp hp _ _ hj hr ht
  unfold Before at *; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {n j r : I → Nat} {k : I → Tape}
  {v : I → VectorI}

local instance beforeDecidable (f : Tape) (x y : Nat) : Decidable (Before f x y) := by
  unfold Before; infer_instance

theorem Ordered.before (h : Ordered e a n k) (hx : Know e j) (hr : Know e r)
    (hi : ∀ i, j i<n i) (hl : ∀ i, r i<n i) :
    Flag e (fun i => decide (Before (k i) (j i) (r i))) := by
  have hj := h.key.get (Refines.refl _) hx hi
  have hb := h.key.get (Refines.refl _) hr hl
  apply ((Flag.lt h.room hj hb).or ((Flag.eq h.room hj hb).and (Flag.lt h.room hx hr))).congr
  intro i; simp [Before]

theorem Ordered.inverse (p : Ordered e a n k) (hx : Know e j)
    (hi : ∀ i, j i<n i) (hr : ∀ i, r i<n i)
    (he : ∀ i, nth (sortedIdx (n i) (k i) (orderDepth (a i))) (r i)=j i) :
    Eval e r (fun i => (a i).Z^2) := by
  apply (bisection (t:=fun _ => 0) p.room p.L p.logBits
    (fun i => Nat.le_trans (Nat.le_of_lt (hr _)) (p.bound i)) _).mono
  · intro i; rw [steps,Nat.mul_one]; exact depth_cost _
  intro J g f y hf hy hp
  have hh := p.pull hf
  apply Eval.casesLE hy hh.size
  · let P := fun i => y i≤n (f i)
    have hj (i : Subtype P) : y i.val-1<n (f i.val) := by
      have := i.property; have := hp i.val; unfold P at *; omega
    have hg := g.on_refines (Subtype.val (p:=P))
    have h₁ := hh.pull hg
    have hz := h₁.sorted.cell ((hy.sub hh.room.one).cut P) (by
      simp only [sorted_length]; exact hj)
    have hu := h₁.before hz (hx.pull (hf.trans hg)) (fun i => nth_sorted_lt (hj i))
      (fun _ => hi _)
    apply Eval.congr (hu.neg h₁.room)
    intro i
    have hm : ∀ j<n (f i.val), k (f i.val) j<2^orderDepth (a (f i.val)) := by
      rw [order_limit]; exact p.limit _
    have h₂ := indexed_lt (sorted_before hm)
      (j:=r (f i.val)) (r:=y i.val-1) (by rw [sorted_length]; exact hj i)
      (by rw [sorted_length]; exact hr _)
    rw [he] at h₂
    apply congrArg Probe.bit
    have := hp i.val
    simp only [←decide_not,decide_eq_decide,←h₂]
    omega
  apply ((hh.room.one.cut _).eval _).congr
  intro i
  have hl : r (f i.val)<y i.val := Nat.lt_trans (hr _) i.property
  exact (bit_eq (decide_eq_true hl)).symm

theorem Ordered.keySorted (p : Ordered e a n (fun i x => bias (a i) (v i x)))
    (hv : ∀ i x, narrow (a i) (v i x)) (hj : Know e j) (hl : ∀ i, j i<n i) :
    Know e (fun i => Dense.atRank (n i) (v i) (j i)) := by
  apply (p.sorted.cell hj (fun i => by rw [sorted_length]; exact hl _)).congr
  intro i; rw [signed_sort (hv i)]; rfl

theorem Ordered.rank (p : Ordered e a n (fun i x => bias (a i) (v i x)))
    (hv : ∀ i x, narrow (a i) (v i x)) (hj : Know e j) (hl : ∀ i, j i<n i) :
    Eval e (fun i => Dense.rank (n i) (v i) (j i)) (fun i => (a i).Z^2) := by
  apply p.inverse hj hl (fun i => (Dense.rank_eq (hl i) (v i)).1)
  intro i; rw [signed_sort (hv i)]; exact (Dense.rank_eq (hl i) (v i)).2

end RangeMode.AG
