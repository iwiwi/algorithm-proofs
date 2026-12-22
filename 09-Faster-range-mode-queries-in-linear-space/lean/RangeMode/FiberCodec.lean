module

public import RangeMode.FiberAdaptive

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Adaptive
variable {p : Panel}

def win (z : Adaptive p) (k : Nat) (vs : Bag) (a : Data) :=
  ∃ es, z.Excess k vs a es

noncomputable def rest (z : Adaptive p) (k : Nat) (vs : Bag) (a : Data)
    (h : z.win k vs a) (hk : k ≤ 2^(p.l+1)) : Bag :=
  let hx := Classical.choose_spec h
  Classical.choose (Panel.keep hx.nd (fun e he => (hx.ends e he).1) (Nat.lt_of_lt_of_le hx.len hk))

theorem rest_spec {z : Adaptive p} {k : Nat} {vs : Bag} {a : Data}
    (h : z.win k vs a) (hk : k ≤ 2^(p.l+1)) :
    ∃ es, z.Excess k vs a es ∧ p.Keep es (z.rest k vs a h hk) :=
  ⟨Classical.choose h,Classical.choose_spec h,Classical.choose_spec
    (Panel.keep (Classical.choose_spec h).nd
      (fun e he => ((Classical.choose_spec h).ends e he).1)
      (Nat.lt_of_lt_of_le (Classical.choose_spec h).len hk))⟩

noncomputable def payload (z : Adaptive p) (k : Nat) (vs : Bag) (m : Data)
    (h : z.win k vs (z.seen m vs)) (hk : k ≤ 2^(p.l+1)) :=
  pair (p.w^vs.length) (word p.w m (z.rest k vs (z.seen m vs) h hk)) (word p.w (z.store m) vs)

theorem payload_size {z : Adaptive p} {k : Nat} {vs : Bag} {m : Data}
    (hm : p.valid m) (h : z.win k vs (z.seen m vs)) (hk : k ≤ 2^(p.l+1)) :
    z.payload k vs m h hk < p.w^(p.n-1) ∧ 0 < p.n := by
  obtain ⟨es,he,hh⟩ := rest_spec h hk
  have hv := he.more
  have hl := hh.len
  refine ⟨Nat.lt_of_lt_of_le (pair_lt (word_lt hm _)
    (word_lt (z.fw m hm) vs)) ?_,by omega⟩
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (Nat.lt_trans (by decide) p.hw) (by omega)

theorem payload_eq {z : Adaptive p} {k : Nat} {vs : Bag} {m m' : Data}
    {h : z.win k vs (z.seen m vs)} {h' : z.win k vs (z.seen m' vs)}
    {hk : k ≤ 2^(p.l+1)} (hm : p.valid m) (hm' : p.valid m')
    (he : z.payload k vs m h hk = z.payload k vs m' h' hk) : ∀ i < p.n, m i = m' i := by
  obtain ⟨hf,hg⟩ := pair_eq (word_lt (z.fw m hm) vs) (word_lt (z.fw m' hm') vs) he
  have hh := word_eq (z.fw m hm) (z.fw m' hm') hg
  have hu : z.seen m vs = z.seen m' vs := by
    funext i
    by_cases hi : i ∈ vs
    · simp [seen,hi,hh i hi]
    simp [seen,hi]
  have hm₀ : z.rest k vs (z.seen m vs) h hk = z.rest k vs (z.seen m' vs) h' hk := by
    congr
  obtain ⟨es,hs,ht⟩ := rest_spec h hk
  change word p.w m (z.rest k vs (z.seen m vs) h hk) =
    word p.w m' (z.rest k vs (z.seen m' vs) h' hk) at hf
  rw [← hm₀] at hf
  apply ht.recover _ _ hm hm' (word_eq hm hm' hf)
  intro e he
  rw [← z.readout hm hs e he,hu]
  exact z.readout hm' (hu ▸ hs) _ he

end Adaptive

end RangeMode.Fiber
