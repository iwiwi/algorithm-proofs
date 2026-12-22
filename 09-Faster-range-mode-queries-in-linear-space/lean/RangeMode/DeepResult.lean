module

public import RangeMode.DeepProductBounds

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Scheme

theorem shelf_size {e : Scheme} {m : Nat} (h : m ≤ e.D*e.S) :
    e.frame.shelfSize m ≤ 7*e.N := by
  have hh : e.frame.Q/e.frame.p.t = e.D*e.X := by
    change e.frame.Q/e.t = e.D*e.X
    rw [e.frame_Q,e.Q_eq,Nat.mul_div_cancel _ e.tp]
  have hu : Contour.selWords e.frame.p.t ≤ e.N := by
    change 2^(2*e.t)*e.t ≤ _
    rw [Nat.mul_comm 2,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ e.tiny)
    change e.Z^2*e.Z ≤ e.N
    rw [← Nat.pow_succ]
    exact Nat.le_trans (d_large (by decide)) e.DN
  have hc : m*Contour.rowWords (e.D*e.X) ≤ 6*e.N := by
    rw [show Contour.rowWords (e.D*e.X) = 6*(e.D*e.X) by unfold Contour.rowWords; omega,
      Nat.mul_left_comm,← e.volume',Nat.pow_two]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    exact Nat.le_of_eq (by ac_rfl)
  rw [Frame.shelfSize,hh]; omega

theorem high_space (e : Scheme) :
    e.D+e.frame.upperSize e.B+256+e.L^2*256 ≤ 590*e.N := by
  have hc := shelf_size (e := e) (m := e.D) (Nat.le_mul_of_pos_right _ e.sp)
  have hm : e.frame.brief ≤ 8*e.N := by
    change e.G*(e.G*(4*2)) ≤ _
    rw [← Nat.mul_assoc,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (e.seed_le 0) (compressed (by decide)))
  have hg : e.G*e.B ≤ e.N := Nat.le_trans (Nat.mul_le_mul_right _ e.GQ) (Nat.le_of_eq e.cover)
  have he : e.L^2 ≤ e.N := Nat.le_trans (Nat.pow_le_pow_left e.scope _)
    (Nat.le_trans (d_large (e := e) (by decide)) e.DN)
  have hd := e.DN
  have hp := e.dp
  have hm' := e.assess
  have hx := e.prod_space
  unfold Frame.upperSize Frame.columnsSize Frame.contestSize Frame.windowCells Frame.selectCells
  change e.D + ((e.frame.p.D+(e.frame.p.D+(e.frame.shelfSize e.frame.p.D+e.B*e.frame.Q))+
      (e.G*e.B+(e.frame.brief+(e.sim.costs+e.frame.prodCells)))))
     +256+e.L^2*256 ≤ _
  rw [e.frame_D,e.frame_Q,Nat.mul_comm e.B,e.cover]
  omega

theorem space {e : Scheme} (hv : e.v = 0) (n : Nat) : e.config.words n ≤ 5*n+600*e.N := by
  have hh := shelf_size (e := e) (m := e.F) (by simp [e.F_eq,X,hv])
  have hu := e.high_space
  change n+(n+(n+(n+n)))+
    (e.frame.p.D + (e.frame.upperSize e.B+e.frame.shelfSize e.F))
     +256+e.L^2*256 ≤ _
  rw [e.frame_D]; omega

theorem rate {e : Scheme} {n L : Nat} (h : e.N ≤ 4*n)
    (hf : L ≤ 2*factor e.c*e.t) (hs : e.S ≤ 2*(height L+1)) :
    e.B^2*L^2 ≤ (2*factor e.c)^2*8*n*(height L+1) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2))
  rw [Nat.mul_pow,Nat.mul_left_comm,← Nat.mul_pow,e.Bt,Nat.mul_pow e.D,Nat.pow_two e.S,
    ← Nat.mul_assoc (e.D^2),Nat.mul_assoc _ 8 n,Nat.mul_assoc ((2*factor e.c)^2) (8*n)]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.le_mul_of_pos_right _ e.xp)
    (Nat.le_trans (Nat.le_of_eq e.volume') h)) hs)
  rw [Nat.mul_mul_mul_comm,← Nat.mul_assoc]
  exact Nat.le_refl _

end Scheme

def coefficient (c : Bulk.Core) := (400000+4*Scheme.charge c)^2*(2*factor c)^2*8

theorem cutoff (n : Nat) (hn : 0 < n) :
    n < 2^(n.log2+1) ∧ 2^(n.log2+1) ≤ 2*n := by
  rw [Nat.pow_succ']
  exact ⟨by rw [← Nat.pow_succ']; exact Nat.lt_log2_self,
    Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hn))⟩

/-- The constant h accounts for any fixed tables shared across all products.
Input keys are natural numbers. The physical interpretation takes one
word per input key and a sufficiently large constant times log n bits per
arithmetic or address field, as specified in the report. -/
theorem windows (c : Bulk.Core) (h : Nat) {n : Nat} (hp : 0 < n)
    (hn : onset c ≤ n.log2+1) (hh : h ≤ n) :
    let L := n.log2+1
    ∃ z : Config, z.frame.p.l ≤ L+1 ∧ z.words n+h ≤ 2406*n ∧
    ∀ A : List Nat, A.length = n →
    ∀ mem : Mem, Agrees (z.body n) mem (z.build A) →
    ∀ l r, l < r → r ≤ n →
      let x := z.query n mem l r
      Exact A l r x.val ∧ x.time^2*L^2 ≤ coefficient c*n*(height L+1) := by
  intro L
  obtain ⟨e,hc,hv,hl,hu,hf,hs⟩ := provision c hn
  rw [show 2*e.d+e.u=e.L by unfold Scheme.L; omega] at hu hl
  have low : n < e.N :=
    Nat.lt_of_lt_of_le (cutoff n hp).1 (Nat.pow_le_pow_right (by decide) hl)
  have up : e.N ≤ 4*n := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    rw [Nat.pow_succ']
    have := (cutoff n hp).2; omega
  refine ⟨e.config,hu,by have := Scheme.space hv n; omega,?_⟩
  intro A ha mem hm l r hl hr
  have he : A.length < e.config.Q*e.config.B := by rw [ha,e.allocated]; exact low
  obtain ⟨hx,ht⟩ := Config.query_spec he (ha.symm ▸ hm) hl (ha.symm ▸ hr)
  rw [ha] at ht hx
  refine ⟨hx,?_⟩
  have ht' : (e.config.query n mem l r).time ≤ (400000+4*Scheme.charge e.c)*e.B :=
    Nat.le_trans ht e.time_le
  rw [← hc] at hf ⊢
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht' 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Scheme.rate up hf hs))
  unfold coefficient
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,L])

end RangeMode.Deep
