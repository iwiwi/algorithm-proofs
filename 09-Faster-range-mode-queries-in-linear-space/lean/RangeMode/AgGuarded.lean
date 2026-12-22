module

public import RangeMode.AgExtremes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {A : List Nat} {a : Band.Params} {p : State}
  {l z C D K : Nat} {b : Block}

theorem Asks.guarded (h : Asks Bulk.standard b C)
    (hd : queryBudget (K+6+C)≤D) (hs : Fine.Linked Bulk.standard A.length a)
    (hp : Installed A a p) (hK : 2^K ≤ A.length)
    (hl : l<z) (hz : z≤A.length) :
    Answers (bySize K b initAsk).program D A p l z := by
  have hv := hp.start hs hl hz
  obtain ⟨u,hu,he⟩ := h (r:=(startQuery p A.length l z).reg) hs (hp.memory hs) hp.pad
    rfl rfl rfl hl hz hv
  have hh := hu.above hv.1 (width_one _) rfl rfl hK initAsk
  obtain ⟨k,hk,hf,hw,hk'⟩ := hh.finish hv
  have ht : k≤(K+6+C+1)*a.B := by
    have := Nat.le_mul_of_pos_right (K+6) a.bp
    have := a.bp
    rw [Nat.succ_mul,Nat.add_mul (K+6)]; omega
  have hm : (queryArena A.length a).hi≤p.reg 0+D*parameter A.length := by
    rw [hp.length,←scale hs]
    have := query_linear a
    rw [hs.schedule.core] at this
    exact Nat.add_le_add_left (Nat.le_trans this (Nat.mul_le_mul_right _
      (Nat.le_trans (thirdBudget _) hd))) _
  refine ⟨k,_,hf,within_mono hw hm,?_,he,?_,rate_le ht hd hs.pace⟩
  · intro j hj i hi
    exact (hk' j hj i (hp.length ▸ hi : i<kept A.length)).trans (ite_eq_left hi)
  rw [←scale hs]
  exact Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.le_trans (firstBudget _) hd))

structure QueryPair (K : Nat) (q : Program) (C : Nat) : Prop where
  big : ∀ {A : List Nat} {a : Band.Params} {p},
    Fine.Linked Bulk.standard A.length a → Installed A a p → 2^K≤A.length →
    ∀ l z, l<z → z≤A.length → Answers q C A p l z
  small : ∀ {A : List Nat} {p}, ShortIndex A p → A.length<2^K →
    ∀ l z, l<z → z≤A.length → Answers q C A p l z

theorem query_pair (K : Nat) :
    ∃ q C, ∀ D≥C, QueryPair K q D := by
  obtain ⟨b,C,hb⟩ := ask Bulk.standard
  obtain ⟨D,hD⟩ := finite_bound (shortRate K) (2^K)
  refine ⟨(bySize K b initAsk).program,queryBudget (K+6+C)+D,fun _ hd =>
    ⟨fun hs hp hK _ _ hl hz => hb.guarded (by omega) hs hp hK hl hz,?_⟩⟩
  intro A p hp hs l z hl hz
  exact hp.answers hs (Nat.le_trans (hD _ hs) (by omega)) b hl hz

/-- Every nonempty admissible input has a linear retained index for
one fixed RAM query program. This quantifier order makes no assertion
about the program computing the retained index. -/
theorem retained_all :
    ∃ ask C, 0<C ∧ ∀ A : List Nat, 0<A.length →
      (∀ x∈A, x<2^words 20 A.length) →
      ∃ pre, Valid (words 20 A.length) pre ∧ pre.reg 0+1≤16385*A.length ∧
        ∀ l z, l<z → z≤A.length → Answers ask C A pre l z := by
  obtain ⟨K,hK⟩ := above_cutoff
  obtain ⟨q,C,hq⟩ := query_pair K
  have h := hq (C+1) (Nat.le_succ _)
  refine ⟨q,C+1,Nat.succ_pos _,?_⟩
  intro A hn hx
  rcases Nat.lt_or_ge A.length (2^K) with hs|hs
  · obtain ⟨u,v,_,hi⟩ := init_run hn hx
    have hp := hi 0
    refine ⟨_,hp.valid,?_,h.small hp hs⟩
    rw [hp.length]; omega
  have ht := Fine.link (c:=Bulk.standard) hn ((hK _ hn).mpr hs)
  obtain ⟨p,hp⟩ := has_index A ht hx
  exact ⟨p,hp.valid,by rw [hp.length]; unfold kept; omega,h.big ht hp hs⟩

end RangeMode.AG
