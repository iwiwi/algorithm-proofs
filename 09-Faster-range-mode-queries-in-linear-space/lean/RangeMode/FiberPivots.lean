module

public import RangeMode.FiberErase

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Panel

theorem pivots {p : Panel} {x : Bag} (hx : x.Nodup) (hb : ∀ a ∈ x, a < p.q)
    (hl : x.length < 2^(p.l+1)) : ∃ D, p.Delete x D := by
  suffices ∀ u : Nat, ∀ es : Bag, es.Nodup → (∀ a ∈ es, a < p.q) →
      es.length ≤ u → es.length < 2^(p.l+1) → ∃ D, p.Delete es D from
    this x.length x hx hb (Nat.le_refl _) hl
  intro u
  induction u with
  | zero =>
    intro es _ _ hn _
    exact ⟨[],by simp,by simpa using (Nat.eq_zero_of_le_zero hn).symm,by simp,
      fun _ _ _ _ h _ i hi => h i hi (by simp)⟩
  | succ u ih =>
    intro es hy he hn hl
    by_cases hem : es = []
    · exact ⟨[],by simp,by simp [hem],by simp,fun _ _ _ _ h _ i hi => h i hi (by simp)⟩
    obtain ⟨a,ha,I,hI,hi,hs⟩ := isolate (k := p.k) (t := p.t) hy he hem hl
    obtain ⟨j,hj,hc,hj'⟩ := p.fiber _ (he _ ha) I hI hi
    have hu := List.length_erase_of_mem ha
    have hu' := List.length_pos_of_mem ha
    have sub : es.erase a ⊆ es := List.erase_sublist.subset
    obtain ⟨D,hd⟩ := ih (es.erase a) (hy.erase _) (fun b h => he _ (sub h))
      (by omega) (by omega)
    have hz (b : Nat) (hb : b ∈ es.erase a) : p.C b j = 0 := by
      apply Classical.byContradiction; intro hc'
      have hh := hs b (sub hb) (hj' b (he b (sub hb)) hc')
      exact hy.not_mem_erase (hh.symm ▸ hb)
    have hD : j ∉ D := by
      intro h
      obtain ⟨b,hb,hg⟩ := (hd.touch _ h).2
      exact hg (hz b hb)
    refine ⟨j::D,List.nodup_cons.mpr ⟨hD,hd.nd⟩,?_,?_,?_⟩
    · rw [List.length_cons,hd.len]; omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨hj,a,ha,by omega⟩
      obtain ⟨hg,e,he',he''⟩ := hd.touch b hb
      exact ⟨hg,e,sub he',he''⟩
    · intro m m' hm hm' hg hf
      apply recover_unit hm hm' hj hc _ (hf _ ha)
      apply hd.recover _ _ hm (fun r => by simp only [put]; split; exact hm _; exact hm' _)
      · intro i hi hh
        by_cases hij : i=j
        · simp [put,hij]
        rw [hg i hi (by simp [hij,hh])]; simp [put,hij]
      · intro b hb
        rw [hf _ (sub hb),get,get,value,value,update _ _ hj,hz _ hb,Int.zero_mul,Int.add_zero]

structure Keep (p : Panel) (es R : Bag) : Prop where
  len : R.length + es.length = p.n
  recover : ∀ m m', p.valid m → p.valid m' →
    (∀ i ∈ R, m i = m' i) → (∀ e ∈ es, p.get m e = p.get m' e) →
    ∀ i < p.n, m i = m' i

theorem keep {p : Panel} {es : Bag} (hx : es.Nodup) (hb : ∀ a ∈ es, a < p.q)
    (hl : es.length < 2^(p.l+1)) : ∃ R, p.Keep es R := by
  obtain ⟨D,hd⟩ := pivots hx hb hl
  refine ⟨surviving p.n D,?_,fun _ _ h h' he => hd.recover _ _ h h' (fun i hi hg =>
    he _ (by simp [surviving,hi,hg]))⟩
  have hh := halves (List.range p.n) (fun i => decide (i ∈ D))
  let A := (List.range p.n).filter fun i => decide (i ∈ D)
  change A.length+(surviving p.n D).length = _ at hh
  have he : A.length = D.length := by
    apply Nat.le_antisymm
    · exact count_sub (List.Nodup.sublist List.filter_sublist List.nodup_range)
        (fun _ hg => of_decide_eq_true (List.mem_filter.mp hg).2)
    · exact count_sub hd.nd
        (fun i hg => List.mem_filter.mpr ⟨List.mem_range.mpr (hd.touch _ hg).1,decide_eq_true hg⟩)
  rw [he,hd.len,List.length_range] at hh
  omega

end Panel

end RangeMode.Fiber
