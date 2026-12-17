module

public import Sorting.Share

@[expose] public section

/-!
# A comparison tree for one long-slot operation
-/

namespace Sorting.Jitter
noncomputable section
open Finset
open scoped Classical

def Selected (ν v : ℝ) (dir : Bool) (y z : Span) :=
  if dir then z.lo = y.lo ∧ |z.hi-v| ≤ ν/10000000
  else z.hi = y.hi ∧ |z.lo-v| ≤ ν/10000000

def wanted (s : Span) (K : ℕ) (W : ℝ → Prop) (i : ℕ) :=
  if W (node s K i) then (1:ℝ) else 0

variable {I Ω Q α : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ}
  {p : I} {u : Finset I} {R K k m d : ℕ} {g b B θ U q ν : ℝ}
  {z s : Span} {dir : Bool} {y : I → Span} {W : ℝ → Prop}
  {v : Finset α} {r : α → ℝ}

theorem want_mem (s : Span) (K : ℕ) (W : ℝ → Prop) (i : ℕ) : In01 (wanted s K W i) := by
  unfold wanted
  split <;> constructor <;> norm_num

theorem compare_all (c : Oracle f P X) (h : p ∉ u) :
    Game f P (fun ω (a : I → Bool) n =>
      n = u.card ∧ ∀ i ∈ u, side (a i) (X i ω) (X p ω)) := by
  induction u using Finset.induction_on with
  | empty => exact Game.done (fun _ => true) (by simp)
  | @insert i u hi ih =>
    have hp : i ≠ p := by intro he;subst i;exact h (mem_insert_self _ _)
    obtain ⟨q,hq⟩ := c.cmp i p hp
    have hg := ih (fun h' => h (mem_insert_of_mem h'))
    apply Game.ask q
    · apply Game.ret (hg.mono (fun _ h => h.1) (fun _ _ _ _ h => h))
        (fun a _ j => if j = i then true else a j)
      intro ω hω a n ha
      refine ⟨by simp [ha.1,hi],?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp only;exact (hq _ hω.1).1 hω.2
      · simp only [ite_eq_right (show j ≠ i by intro he;subst j;contradiction)]
        exact ha.2 j hj
    · apply Game.ret (hg.mono (fun _ h => h.1) (fun _ _ _ _ h => h))
        (fun a _ j => if j = i then false else a j)
      intro ω hω a n ha
      refine ⟨by simp [ha.1,hi],?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp only;exact (hq _ hω.1).2 hω.2
      · simp only [ite_eq_right (show j ≠ i by intro he;subst j;contradiction)]
        exact ha.2 j hj

theorem award {t : Span} {j : ℕ} (h : Ready s ν dir u y) (a : I → Bool)
    (ht : At ν (node s K j) s t) (W : ℝ → Prop) :
    ∃ w ⊆ u, (w.card:ℝ) = rate a dir u * wanted s K W j ∧
      (w = ∅ ∨ ∃ x, W x ∧ ∀ i ∈ w, Selected ν x dir (y i) (cutAll y t a i)) := by
  by_cases he : W (node s K j)
  · refine ⟨u.filter (fun i => a i = dir),filter_subset _ _,?_,Or.inr ⟨_,he,?_⟩⟩
    · rw [wanted,ite_eq_left he,mul_one,rate]
      simp only [agrees,sum_boole]
    · intro i hi
      obtain ⟨hi',hi''⟩ := mem_filter.mp hi
      rw [cutAll,hi'']
      exact (h.cross i hi').ends ht
  · exact ⟨∅,empty_subset _,by simp [wanted,he],Or.inl rfl⟩

structure Outcome (X : I → Ω → ℝ) (ω : Ω) (p : I) (u : Finset I) (y : I → Span)
    (dir : Bool) (W : ℝ → Prop) (B θ ν q : ℝ) (d : ℕ) (o : (I → Span) × Span)
    (n : ℕ) : Prop where
  unit : ∀ i ∈ u, (o.1 i).Within 1 ∧ (o.1 i).Has (X i ω)
  pivot : o.2.Within 1 ∧ o.2.Has (X p ω)
  bonus : ∃ w ⊆ u, (w = ∅ ∨ ∃ x, W x ∧ ∀ i ∈ w, Selected ν x dir (y i) (o.1 i)) ∧
    (d:ℝ)+n + delta u y o.1 B θ + o.2.fee B θ - (y p).fee B θ ≤
      2*q*w.card - ν*u.card/2

theorem star (c : Oracle f P X) (hp : p ∉ u)
    (hx : ∀ ω, P ω → s.Has (X p ω) ∧ ∀ i ∈ u, (y i).Has (X i ω))
    (hs : Rules R K m g b B θ ν q) (hk : K = 2^k) (hm : u.card = m)
    (h : Ready s ν dir u y) (hc : Coarse R g b U v r s d)
    (hz : (y p).Within 1) (hz' : (y p).len = U)
    (hl : (d:ℝ)+lg s.len-lg U ≤ 2*(b*g^10))
    (hv : 2*ν ≤ q*mean K (wanted s K W)) :
    Game f P (fun ω => Outcome X ω p u y dir W B θ ν q d) := by
  apply (compare_all c hp).bind
  intro a n
  have ht := h.fine hs hm hc (fun j _ => want_mem s K W j) a
  have hh := fine_search ht hk (c.cut p) (fun ω hω => (hx _ hω).1)
  apply Game.ret (hh.mono (fun _ h => h.1) (fun _ _ _ _ h => h))
    (fun o _ => (cutAll y o.2 a,o.2))
  rintro ω hω ⟨i,t⟩ e ⟨ht',hf⟩
  obtain ⟨ha,_⟩ := hs.at_node hc hf
  obtain ⟨w,hw,hw',h₁⟩ := award h a ha W
  have hcost := combined h hs hm hc hz hz' hl hv (want_mem s K W i).1 hf
  refine ⟨?_,⟨hc.inside.inner ha.inside,ht'⟩,w,hw,h₁,?_⟩
  · intro j hj
    have he := h.cross j hj
    exact ⟨(h.unit _ hj).inner (he.valid ha.inside _).1,
      he.has ha.inside ((hx ω hω.1).2 j hj) ht' (hω.2.2 _ hj)⟩
  · rw [Nat.cast_add,hω.2.1,hm,hw',← add_assoc]
    exact hcost

end
end Sorting.Jitter
