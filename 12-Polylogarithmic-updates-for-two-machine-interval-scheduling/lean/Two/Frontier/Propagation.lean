module
public import Two.Frontier.DeskRate

@[expose] public section
namespace Two
open Keys Agenda

theorem Relay.gatherBack (q : Signals) {r : Nat} (s : 1 ≤ r) (t : r ≤ q.count) :
    q.gather (r-1) = (q.gather r).union (q.issue r) := by
  ext z
  simp only [Signals.gather,mem_union,mem_stockpile]
  constructor
  · rintro (⟨i,l,h,m⟩|m)
    · by_cases b : i=r
      · exact .inr (b ▸ m)
      exact .inl (.inl ⟨i,by omega,h,m⟩)
    exact .inl (.inr m)
  · rintro ((⟨i,l,h,m⟩|m)|m)
    · exact .inl ⟨i,by omega,h,m⟩
    · exact .inr m
    exact .inl ⟨r,by omega,t,m⟩

theorem Relay.gatherLast (q : Signals) :
    q.gather q.count = (q.drop q.count).union ((q.now (q.count+1)).union q.fresh) := by
  ext
  simp only [Signals.gather,mem_union,mem_stockpile]
  grind

namespace Transition

/-- Keep only the suffix entries that have not already been activated.
An old activation implies all earlier activations. -/
def passOn (P : Int) (b : Bool) (t : Transition) (i : Nat) :=
  (t.inc P b i).diff (t.prior.site i).base.onSet

variable {P : Int} {b : Bool} {t : Transition} {H h j i n a : Nat} {d e : Agenda}

theorem Prepared.transferBack (v : t.Prepared P b H h j d e a n)
    (s : 1 < i) (u : i ≤ t.keep) :
    ((t.passOn P b i).union ((t.signals P b).issue i)).diff
      (t.prior.site (i-1)).base.onSet = t.passOn P b (i-1) := by
  unfold passOn inc
  rw [Relay.gatherBack _ (by omega : 1 ≤ i) u]
  ext z
  have y := v.old.state.active i s (Nat.le_trans u v.next.stop) z
  simp only [mem_diff,mem_union]
  grind

theorem Prepared.capped (v : t.Prepared P b H h j d e a n)
    (s : 1 ≤ i) (u : i ≤ t.keep) :
    Inside P (t.passOn P b i) ∧ (t.passOn P b i).size ≤ t.invoice P b i := by
  have h := (v.step s u).volume v.old.pos
  have w : (t.passOn P b i).size ≤
      ((t.after P b i).active.diff (t.before i).active).size := by
    apply card_mono
    intro z m
    obtain ⟨x,y⟩ := (mem_diff ..).mp m
    refine (mem_diff ..).mpr ⟨?_,y⟩
    change z ∈ (t.sites P b i).base.onSet
    rw [trigger P b s u]
    exact (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr x)))
  refine ⟨(v.relay s u).diff _,Nat.le_trans w (Nat.le_trans ?_ (basicFee s))⟩
  unfold Station.news at h
  unfold fee
  omega

theorem resulting (P : Int) (b : Bool) (s : 1 ≤ i) (u : i ≤ t.keep) :
    (t.after P b i).active =
    ((t.before i).active.union (t.passOn P b i)).union (t.after P b i).raw.fronts := by
  change (t.sites P b i).base.onSet =
    ((t.prior.site i).base.onSet.union (t.passOn P b i)).union (t.sites P b i).base.seen.fronts
  rw [trigger P b s u]
  ext
  simp only [Relay.Signals.applyTo,passOn,inc,mem_union,mem_diff]
  grind

end Transition
end Two
