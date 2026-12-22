module

public import RangeMode.AgReusable

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Separate the guarded program's linear dependence on the fixed
cutoff exponent from the variable part of its clock. -/
def extra (c : Nat) := 6+queryBudget c
def meter (K c n : Nat) := (K+extra c)*parameter n

variable {A : List Nat} {p : State} {a : Band.Params} {b : Block} {K c d : Nat}

theorem Asks.large (hq : Asks Bulk.standard b c) (hs : Fine.Linked Bulk.standard A.length a)
    (hp : Installed A a p) (hK : 2^K≤A.length) :
    ReadyIndex (bySize K b initAsk).program A (p.reg 0)
      (retained p (p.reg 0)) (meter K c A.length) := by
  refine ⟨frozen_pre hp.valid (by rw [hp.length]; unfold kept; have := hs.clock.pos; omega),?_⟩
  intro l z hl hz
  have hv := hp.start hs hl hz
  obtain ⟨u,hu,he⟩ := hq (r:=(startQuery p A.length l z).reg) hs (hp.memory hs) hp.pad
    rfl rfl rfl hl hz hv
  obtain ⟨k,hk,hf,hw,hk'⟩ := (hu.above hv.1 (width_one _) rfl rfl hK initAsk).finish hv
  have ht : k≤meter K c A.length := by
    rw [meter,←scale hs,extra,←Nat.add_assoc,Nat.add_mul]
    have := Nat.le_mul_of_pos_right (K+6) a.bp
    have hh := Nat.mul_le_mul_right a.B (firstBudget c)
    rw [Nat.succ_mul] at hh
    have := a.bp; omega
  have hm : (queryArena A.length a).hi≤p.reg 0+meter K c A.length := by
    rw [hp.length,meter,←scale hs]
    have := query_linear a
    rw [hs.schedule.core] at this
    exact Nat.add_le_add_left (Nat.le_trans this (Nat.mul_le_mul_right _
      (Nat.le_trans (thirdBudget c) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))))) _
  refine ⟨k,_,hf,ht,within_mono hw hm,?_,rfl,he⟩
  intro j hj
  exact (hk' j hj).weaken (Nat.le_of_eq hp.length)

theorem ShortIndex.service (hp : ShortIndex A p) (hn : 0<A.length) (hs : A.length<2^K)
    (hd : shortRate K A.length≤d) (b : Block) :
    ReadyIndex (bySize K b initAsk).program A (p.reg 0)
      (retained p (p.reg 0)) (d*parameter A.length) := by
  refine ⟨frozen_pre hp.valid (by rw [hp.length]; omega),?_⟩
  intro l z hl hz
  have hv := hp.start hl hz
  obtain ⟨u,hu,he⟩ := hp.go hl hz
  obtain ⟨k,hk,hf,hw,hk'⟩ := (hu.below hv.1 (width_one _) rfl rfl hs b).finish hv
  obtain ⟨h₁,h₂,_⟩ := short_estimate hd hn hk
  refine ⟨k,_,hf,h₂,within_mono hw (Nat.le_trans h₁ (Nat.le_add_left ..)),?_,rfl,he⟩
  intro j hj
  exact (hk' j hj).weaken (Nat.le_of_eq hp.length)

theorem Asks.witness (hq : Asks Bulk.standard b c) (ha : Admissible A)
    (hc : Above A.length) (hK : 2^K≤A.length) :
    ∃ m, ReadyIndex (bySize K b initAsk).program A (kept A.length) m (meter K c A.length) := by
  have hs := Fine.link (c:=Bulk.standard) ha.1 hc
  obtain ⟨p,hp⟩ := has_index A hs ha.2
  have hr := hq.large hs hp hK
  rw [hp.length] at hr
  exact ⟨_,hr⟩

theorem service_all :
    ∃ q c, 0<c ∧ ∀ A, Admissible A →
      ∃ h m, ReadyIndex q A h m (c*parameter A.length) := by
  obtain ⟨K,hK⟩ := above_cutoff
  obtain ⟨b,c,hq⟩ := ask Bulk.standard
  obtain ⟨D,hD⟩ := finite_bound (shortRate K) (2^K)
  refine ⟨(bySize K b initAsk).program,K+extra c+D+1,Nat.succ_pos _,?_⟩
  intro A ha
  rcases Nat.lt_or_ge A.length (2^K) with hs|hs
  · obtain ⟨_,_,_,hi⟩ := init_run ha.1 ha.2
    exact ⟨_,_,((hi 0).service ha.1 hs (hD _ hs) b).mono (Nat.mul_le_mul_right _ (by omega))⟩
  obtain ⟨m,hm⟩ := hq.witness ha ((hK _ ha.1).mpr hs) hs
  exact ⟨_,m,hm.mono (Nat.mul_le_mul_right _ (by omega))⟩

end RangeMode.AG
