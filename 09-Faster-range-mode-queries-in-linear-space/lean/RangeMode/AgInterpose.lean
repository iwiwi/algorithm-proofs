module

public import RangeMode.AgAnswer

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Fringe

namespace CallState

variable {c : Bulk.Core}

def Returned (s : CallState c) (r : Tape) :=
  EqTo 24 r s.r ∧ Concrete.Holds s.result (logical r)

theorem interpose (c : Bulk.Core) :
    ∃ b C, ∀ s : CallState c, Valid (Concrete.width s.A.length) ⟨0,s.r,s.m⟩ →
      ∃ u, Goes (queryArena s.A.length s.a) b s.r s.m u s.m (C*s.a.B) ∧ s.Returned u := by
  have hn : Names (env c).d 32 id := fun _ h => h
  obtain ⟨u,C,hu⟩ := (answer c).key 32 id hn
  obtain ⟨v,D,hv⟩ := (answer c).freq 33 id (hn.weaken (Nat.le_succ _))
  refine ⟨((u.seq v).seq (Block.mov 24 32)).seq (Block.mov 26 33),
    2*C+2*D+2,?_⟩
  intro s hs
  have hp : Ready (env c) s (s.r ∘ id) s.m := ⟨EqTo.refl _ _,EqTo.refl _ _⟩
  obtain ⟨x,hx,h₁,h₂⟩ := hu s s.r s.m hp hs
  obtain ⟨y,hy,h₃,h₄⟩ := hv s x s.m (hp.extend hn h₁) (hx.valid hs)
  let z := put y 24 (y 32)
  refine ⟨put z 26 (z 33),(((hx.seq hy).seq (Goes.mov 24 32)).seq (Goes.mov 26 33)).le ?_,?_⟩
  · have := s.a.bp
    have := Nat.le_mul_of_pos_right C s.a.bp
    have := Nat.le_mul_of_pos_right D s.a.bp
    dsimp only
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
    omega
  have hk := (h₃ 32 (by decide)).trans h₂
  refine ⟨((EqTo.after (by decide : 24≤26) z (z 33)).trans
    (EqTo.after (Nat.le_refl 24) y (y 32))).trans
    ((h₃.weaken (by decide)).trans (h₁.weaken (by decide))),?_⟩
  change put z 26 (z 33) 24=s.result.key ∧ put z 26 (z 33) 26=s.result.freq
  simp only [z,put,show (24:Nat)≠26 by decide,show (33:Nat)≠24 by decide,
    ite_false,ite_true,hk,h₄,and_self]

set_option maxHeartbeats 600000 in
theorem finish (s : CallState c) {r : Tape} (hr : s.Returned r)
    (hv : Valid (Concrete.width s.A.length) ⟨0,r,s.m⟩) :
    ∃ u, Goes (queryArena s.A.length s.a) (Block.command Concrete.finish)
      r s.m u s.m ((20+296*s.a.B)*Concrete.finish.cost) ∧ Exact s.A s.l s.z (u 0) := by
  obtain ⟨hl,hu,hz,h₁,h₂⟩ := Fine.region s.a.bp s.low
  obtain ⟨b,he,hb⟩ := Concrete.finish_spec s.index.book.pos hl hu hz s.high s.low
    (r:=logical r) ((hr.1 0 (by decide)).trans s.report.h0)
    ((hr.1 1 (by decide)).trans s.report.h1) ((hr.1 2 (by decide)).trans s.report.h2)
    ((hr.1 20 (by decide)).trans s.report.h10) ((hr.1 22 (by decide)).trans s.report.h11)
    hr.2 s.optimal
  have hm : Concrete.cap s.A.length≤(queryArena s.A.length s.a).hi :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 128≤16384)) (Nat.le_add_right ..)
  obtain ⟨u,hg,hs⟩ := viaExec (a:=queryArena s.A.length s.a) (x:=r)
    (hb.le (k:=20+296*s.a.B) (by omega))
    (Nat.le_of_lt (Concrete.cap_fits s.scale.clock.pos)) hm (Or.inr finish_pure)
    ⟨fun _ => rfl,rfl⟩ hv
  exact ⟨u,hg,by rw [show u 0=b 0 from hs.1 0]; exact he⟩

end CallState

end RangeMode.AG
