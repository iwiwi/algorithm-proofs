module

public import RangeMode.AgCertification

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

/-- A loop with a memory-based stopping condition. The semantic number
of iterations need not fit a register. It is absent from the code. -/
structure Visit {I : Type} (n : I → Nat) where
  i : I
  j : Nat
  le : j≤n i

def Env.visit {I : Type} (e : Env I) (n : I → Nat) (v : I → Nat → Tape) :=
  (e.on (Visit.i (n:=n))).replace (fun p => v p.i p.j)

variable {I : Type} {e : Env I} {n t : I → Nat} {v : I → Nat → Tape}

theorem loop_price (C D n t : Nat) :
    1+C*(t+1)+(1+total n (fun _ => D*(t+1)+C*(t+1)+2))≤
      (C+D+3)*((n+1)*(t+1)+1) := by
  rw [total_const,show D*(t+1)+C*(t+1)=(D+C)*(t+1) from (Nat.add_mul ..).symm]
  have he := Nat.mul_le_mul_left n
    (show (D+C)*(t+1)+2≤(C+D+3)*(t+1) by rw [Nat.add_comm D C,Nat.add_mul (C+D)]; omega)
  rw [Nat.mul_left_comm n] at he
  have hh := Nat.mul_le_mul_right (t+1) (show C≤C+D+3 by omega)
  rw [Nat.succ_mul n,Nat.mul_add (C+D+3) _ 1,Nat.mul_add (C+D+3)]; omega

theorem Act.untilTest (he : Room e) (start : ∀ i, EqTo (e.seen i) (e.m i) (v i 0))
    (stop : Test (e.visit n v) (fun p => decide (p.j=n p.i)) (fun p => t p.i))
    (advance : Act (e.visit n v) (fun p => v p.i (p.j+1)) (fun p => t p.i)) :
    Act e (fun i => v i (n i)) (fun i => (n i+1)*(t i+1)) := by
  intro k ρ hp
  have hn : Names (e.visit n v).d (k+1) ρ := hp.weaken (Nat.le_succ _)
  obtain ⟨c,C,hc⟩ := stop.bit (k+1) ρ hn
  obtain ⟨b,D,hb⟩ := advance (k+1) ρ hn
  let a := ((Block.lit k 1).seq c).seq (Block.loop (k+1) k (b.seq c))
  refine ⟨a,C+D+3,?_⟩
  intro i r m hr hv
  let inv (j : Nat) (u y : Tape) :=
    EqTo k u r ∧ u k=1 ∧ u (k+1)=bit (decide (j=n i)) ∧
    y=overlay (e.seen i) (v i j) m ∧ Valid (e.a i).w ⟨0,u,y⟩
  have test (j : Nat) (hj : j≤n i) (u y : Tape) (hr' : EqTo k u r)
      (ho : u k=1) (hy : y=overlay (e.seen i) (v i j) m)
      (hv' : Valid (e.a i).w ⟨0,u,y⟩) :
      ∃ z, Goes (e.a i) c u y z y (C*(t i+1)) ∧ inv j z y := by
    have ha : Ready (e.visit n v) ⟨i,j,hj⟩ (u ∘ ρ) y :=
      ⟨(hr.extend hp hr').regs, by rw [hy]; exact overlay_first _ _ _⟩
    obtain ⟨z,hg,hz,hx⟩ := hc _ _ _ ha hv'
    exact ⟨z,hg,(hz.weaken (Nat.le_succ _)).trans hr',
      (hz _ (Nat.lt_succ_self _)).trans ho,hx,hy,hg.valid hv'⟩
  have h1 := Goes.lit (a:=e.a i) (r:=r) (m:=m) k
    (Nat.lt_trans (by decide : 1<2) (he.width i))
  obtain ⟨z,hz,hs⟩ := test 0 (Nat.zero_le _) _ m (EqTo.after (Nat.le_refl _) _ _)
    (by simp [put]) (overlay_eq (hr.mem.trans (start i))).symm (h1.valid hv)
  have done (u y : Tape) (hu : inv (n i) u y) : u k≤u (k+1) := by
    rw [hu.2.1,hu.2.2.1,bit_eq (decide_eq_true rfl)]; exact Nat.le_refl _
  have step (j : Nat) (hj : j<n i) (u y : Tape) (hu : inv j u y) :
      u (k+1)<u k ∧ ∃ x w, Goes (e.a i) (b.seq c) u y x w (D*(t i+1)+C*(t i+1)) ∧
        inv (j+1) x w := by
    obtain ⟨hr',ho,hx,hy,hv'⟩ := hu
    refine ⟨by simp [ho,hx,bit,Nat.ne_of_lt hj],?_⟩
    have ha : Ready (e.visit n v) ⟨i,j,Nat.le_of_lt hj⟩ (u ∘ ρ) y :=
      ⟨(hr.extend hp hr').regs, by rw [hy]; exact overlay_first _ _ _⟩
    obtain ⟨w,gw,ew⟩ := hb _ _ _ ha hv'
    obtain ⟨w',h',hw'⟩ := test (j+1) hj w _ ((ew.weaken (Nat.le_succ _)).trans hr')
      ((ew _ (Nat.lt_succ_self _)).trans ho) (by rw [hy]; exact overlay_twice ..) (gw.valid hv')
    exact ⟨_,_,gw.seq h',hw'⟩
  obtain ⟨x,y,hg,hx⟩ := Goes.times (Inv:=inv) (t:=fun _ => D*(t i+1)+C*(t i+1)) hs done step
  rw [hx.2.2.2.1] at hg
  exact ⟨x,((h1.seq hz).seq hg).le (loop_price ..),hx.1⟩

end RangeMode.AG
