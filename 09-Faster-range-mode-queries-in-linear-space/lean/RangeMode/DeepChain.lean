module

public import RangeMode.DeepPass

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Sim

/-- Stages are written last to first in memory. -/
def head : List Nat → Nat
  | [] => 0
  | w::_ => w

def safe (p : Sim) : List Nat → Prop
  | [] => True
  | w::ws => p.Width w ∧ 6*(w*w) ≤ 1024*2^(head ws) ∧ p.safe ws

def space (p : Sim) : List Nat → Nat
  | [] => 0
  | w::ws => p.stepSize w + p.space ws

def image (p : Sim) (X Y : Book) : List Nat → Mem
  | [] => fun _ => 0
  | w::ws => append (p.stepSize w) (p.stepImage w X Y) (p.image X Y ws)

def matchAll (p : Sim) (i j : Nat) : List Nat → Mem → Work Vec
  | [],_ => ⟨p.all,16+16*p.A⟩
  | w::ws,m =>
    let prev := p.matchAll i j ws (view m (p.stepSize w))
    Work.charge (128+prev.time) (p.pass w m i j prev.val)

def time (p : Sim) (ws : List Nat) := 16+16*p.A+ws.length*(256+66000*p.A)

theorem slope {w v a d : Nat} (hg : 6*(w*w) ≤ 1024*2^v) (ha : 2^v*a ≤ 6*d) :
    w*w*a ≤ 1024*d := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right a hg)
  rw [Nat.mul_assoc, Nat.mul_left_comm 6 1024]
  exact Nat.mul_le_mul_left _ ha

theorem chain_spec {p : Sim} {i j : Nat} {X Y : Book} {ws : List Nat} {m : Mem}
    (hw : p.safe ws) (hx : p.Fits X) (hy : p.Fits Y)
    (hm : Agrees (p.space ws) m (p.image X Y ws)) (hi : i < p.G) (hj : j < p.G) :
    let u := p.matchAll i j ws m
    p.Live (X i) (Y j) u.val ∧ 2^(head ws)*p.miss (X i) (Y j) u.val ≤ 6*p.D ∧
    (head ws = p.t → p.Equal (X i) (Y j) u.val) ∧ u.time ≤ p.time ws := by
  induction ws generalizing m with
  | nil =>
    have := p.start (X i) (Y j)
    have := p.ht
    simp only [head,matchAll,Nat.pow_zero,Nat.one_mul,all_live,true_and,time,List.length_nil,
      Nat.zero_mul,Nat.add_zero]
    exact ⟨by omega,fun h => False.elim (by omega),Nat.le_refl _⟩
  | cons w ws ih =>
    rw [safe] at hw
    obtain ⟨hs,hu,_,ht⟩ := ih hw.2.2 (right_part hm)
    obtain ⟨ha,hb,hc,hd⟩ := pass_spec hw.1 hx hy (left_part hm) hi hj hs (slope hw.2.1 hu)
    rw [matchAll,head]
    refine ⟨ha,hb,hc,?_⟩
    simp only [time,List.length_cons,Work.charge] at ht ⊢
    rw [Nat.succ_mul ws.length]
    omega

theorem match_ok {p : Sim} {i j : Nat} {X Y : Book} {ws : List Nat} {m : Mem}
    (hw : p.safe ws) (hl : head ws = p.t) (hx : p.Fits X) (hy : p.Fits Y)
    (hm : Agrees (p.space ws) m (p.image X Y ws)) (hi : i < p.G) (hj : j < p.G) :
    let u := p.matchAll i j ws m
    (∀ r < p.A, u.val r < 2^p.t) ∧ p.Equal (X i) (Y j) u.val ∧ u.time ≤ p.time ws := by
  obtain ⟨hs,_,he,ht⟩ := chain_spec hw hx hy hm hi hj
  exact ⟨hs.bound,he hl,ht⟩

end Sim

end RangeMode.Deep
