module

public import RangeMode.AgInstall

@[expose] public section

namespace RangeMode.AG
open RAM Machine

theorem has_index (A : List Nat) {a : Band.Params} {c : Bulk.Core}
    (h : Fine.Linked c A.length a) (keys : ∀ x∈A, x<2^Concrete.width A.length) :
    ∃ pre, Installed A a pre := by
  obtain ⟨_,p,_,_,_,hs,hb,hv⟩ := Fine.prepare h.clock h.rank keys
  let m := retained p (p.reg 0)
  have hm : Small (Concrete.width A.length) m := by
    intro j; unfold m retained; split
    · exact hv.2 _
    exact Nat.pow_pos (by decide)
  exact ⟨⟨0,put p.reg 0 (kept A.length),install A a m⟩,
    ⟨small_put hv.1 0 (kept_fits h),install_small h keys hm⟩,by simp [put],
    installed h hb⟩

/-- The finished memory exists at every size above the cutoff, without
a preparation time or uniform construction assertion. -/
theorem retained_online :
    ∃ ask C, 0<C ∧ ∀ A : List Nat, 0<A.length → Above A.length →
      (∀ x∈A, x<2^words 20 A.length) →
      ∃ pre, Valid (words 20 A.length) pre ∧ pre.reg 0=16384*A.length ∧
        ∀ l z, l<z → z≤A.length → Answers ask C A pre l z := by
  obtain ⟨ask,C,hC,hh⟩ := online
  refine ⟨ask,C,hC,?_⟩
  intro A hn hc hx
  have hs := Fine.link (c:=Bulk.standard) hn hc
  obtain ⟨p,hp⟩ := has_index A hs hx
  exact ⟨p,hp.valid,hp.length,hh hs hp⟩

end RangeMode.AG
