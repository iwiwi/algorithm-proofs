module

public import RangeMode.AgJumpRecord

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Jump Deep Packed

theorem near_base_mul (a : Band.Params) {n : Nat} (hn : n≤16*a.W) : n≤near a 1 := by
  rw [near,Nat.pow_one,Nat.mul_comm a.W]
  exact Nat.le_trans hn (Nat.mul_le_mul_right _ a.wide)

theorem Ztab (a : Band.Params) : cells a.t≤a.N :=
  Nat.le_trans (Nat.mul_le_mul_left a.Z a.tiny)
    (by rw [←Nat.pow_two]; exact powerN _ (by decide))

theorem weight_length (s : Deep.Mask) (t : Nat) : Deep.weight t s≤t := by
  exact Nat.le_trans (total_bound (n:=t) (f:=fun i => bit (s i)) (fun _ _ => bit_le _))
    (Nat.le_of_eq (Nat.mul_one _))

variable {I : Type} {e : Env I} {a : I → Band.Params} {n q m s : I → Nat} {v : I → Tape}

theorem JumpData.layer (p : JumpData e a n v) (hq : Know e q)
    (he : ∀ i, q i*(a i).t=n i) (hp : ∀ i, 0<q i) (hm : Know e m)
    (hw : ∀ i, m i≤4*(a i).N) (s : I → Nat) :
    Writes e (fun i => size (m i)) (fun i => Jump.layer (q i) (a i).t (v i))
      (fun i => near (a i) 10) s := by
  have hx (i) : size (m i)≤16*(a i).W := by
    unfold size; have := hw i; have := (a i).NW; omega
  have hk := hm.mul p.room.three (p.broad (fun i => by have := hw i; omega))
  apply (Writes.batch (t:=fun i => (a i).Z^7) hk _).mono
  · exact fun i => Nat.le_trans (near_step _ (near_base_mul _ (hx i)) (Nat.le_refl _))
      (near_mono _ (by decide))
  intro J g f j hf hj hi
  have hg := p.pull hf
  exact hg.record (hq.pull hf) (fun _ => he _) (fun _ => hp _) (hj.div hg.room.three)
    (hg.broad (fun i => by
      have hi' : j i<m (f i)*3 := hi i; have := hw (f i); omega))
    (hj.mod hg.room.three)

theorem Scalars.popcount (p : Scalars e a) (hm : Know e m) (hn : Know e n)
    (ht : ∀ i, n i≤(a i).t) :
    Eval e (fun i => Deep.weight (n i) (marked (m i))) n := by
  have h : Access e n (fun i j => bit (marked (m i) j)) (fun _ => 0) := by
    constructor
    intro J g f j hf hj _
    have hg := p.room.pull hf
    exact Flag.eq hg (((hm.pull hf).shr hj).mod hg.two) hg.one
  exact (h.sum p.room hn (p.nat (fun i => Nat.le_trans (weight_length ..)
    (Nat.le_trans (ht i) (Nat.le_trans (a i).tiny (ZN _)))))).mono
    (fun _ => Nat.le_of_eq (Nat.mul_one _))

theorem Scalars.jumpTable (p : Scalars e a) (s : I → Nat) :
    Writes e (fun i => cells (a i).t) (fun i => Jump.table (a i).t)
      (fun i => near (a i) 10) s := by
  have hn := p.Z.mul p.t (p.nat (fun _ => Ztab _))
  apply (Writes.batch (t:=fun i => (a i).t) hn _).mono
  · intro i
    have hs : cells (a i).t≤near (a i) 0 := Nat.le_trans (Ztab _) (Nat.le_trans
      (a i).NW (W_near _ _))
    exact Nat.le_trans (near_step _ (i:=1) hs (by rw [Nat.pow_one]; exact (a i).tiny))
      (near_mono _ (by decide))
  intro J g f j hf hj _
  have hg := p.pull hf
  exact Signed.ofNat ((hg.popcount (hj.div hg.t) (hj.mod hg.t)
    (fun i => Nat.le_of_lt (Nat.mod_lt _ (a (f i)).tp))).mono
    (fun i => Nat.le_of_lt (Nat.mod_lt _ (a (f i)).tp)))

end RangeMode.AG
