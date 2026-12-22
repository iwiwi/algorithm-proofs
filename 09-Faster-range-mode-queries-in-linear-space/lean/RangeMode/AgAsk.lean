module

public import RangeMode.AgInterpose

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- One uniform query block. Unmentioned registers may contain
arbitrary words before the block starts. -/
def Asks (c : Bulk.Core) (b : Block) (C : Nat) : Prop :=
  ∀ {A : List Nat} {a : Band.Params} {r m : Tape} {l z : Nat},
    Fine.Linked c A.length a → StoredIndex A a m →
    (∀ j, kept A.length≤j → m j=0) →
    r 0=A.length → r 1=l → r 2=z → l<z → z≤A.length →
    Valid (Concrete.width A.length) ⟨0,r,m⟩ →
    ∃ u, Goes (queryArena A.length a) b r m u m (C*a.B) ∧ Exact A l z (u 0)

theorem ask_budget (B C d e : Nat) (hp : 0<B) :
    (12+12*B)*d+C*B+(20+296*B)*e ≤ (24*d+C+316*e)*B := by
  have h₁ := Nat.mul_le_mul_right d (by omega : 12+12*B≤24*B)
  have h₂ := Nat.mul_le_mul_right e (by omega : 20+296*B≤316*B)
  rw [Nat.mul_right_comm 24] at h₁
  rw [Nat.mul_right_comm 316] at h₂
  rw [Nat.add_mul _ _ B,Nat.add_mul _ _ B]; omega

theorem ask (c : Bulk.Core) : ∃ b C, Asks c b C := by
  obtain ⟨b,C,hb⟩ := CallState.interpose c
  refine ⟨((Block.command Fine.dispatch).seq b).seq (Block.command Concrete.finish),
    24*Fine.dispatch.cost+C+316*Concrete.finish.cost,?_⟩
  intro A a r m l z h hm hz h0 h1 h2 hlt hle hv
  obtain ⟨w,hw,hd⟩ := Fine.dispatch_spec (r:=logical r) h.clock.toShape hm.book hlt hle
    h0 h1 h2
  have hn : Concrete.cap A.length≤(queryArena A.length a).hi :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 128≤16384)) (Nat.le_add_right ..)
  obtain ⟨x,hx,hs⟩ := viaExec (a:=queryArena A.length a) (x:=r) hd
    (Nat.le_of_lt (Concrete.cap_fits h.clock.pos)) hn (Or.inr dispatch_pure)
    ⟨fun _ => rfl,rfl⟩ hv
  have hr : Fine.Report A a.B l z (logical x) := by
    rw [show logical x=w from funext hs.1]; exact hw
  let s : CallState c := ⟨a,A,l,z,x,m,h,hlt,hle,hm,hz,hr⟩
  obtain ⟨y,hy,hh⟩ := hb s (hx.valid hv)
  obtain ⟨u,hu,he⟩ := s.finish hh (hy.valid (hx.valid hv))
  exact ⟨u,((hx.seq hy).seq hu).le (ask_budget _ _ _ _ a.bp),he⟩

end RangeMode.AG
