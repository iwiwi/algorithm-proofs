module

public import RangeMode.AgStreamWindow

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format)
open Sweep

def listTime (a : Band.Params) := a.B*a.Z^17

theorem screen_eq (a : Band.Params) :
    a.screen.n 0*(a.screen.shape 0).n=a.d :=
  (a.screen.span_size (Nat.zero_le _)).trans a.dim

theorem screenU (a : Band.Params) : a.screen.U=a.d := a.dim

theorem screen_shapes (a : Band.Params) :
    (a.screen.shape 0).n≤a.Q ∧ (a.screen.shape 0).n≤a.Z^11 := by
  have hh : 0<a.screen.n 0 := Nat.mul_pos (by decide) a.bp
  have hb : (a.screen.shape 0).base≤a.Z^10 :=
    Nat.le_trans (base_size _) (Nat.le_trans (Screen.descriptors (Nat.zero_le _))
      (a.power (by decide : 6≤10)))
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ hh)
    (Nat.le_trans (Nat.le_of_eq (screen_eq _)) a.dq),
    Nat.le_trans (Nat.mul_le_mul (Nat.le_trans a.wt a.tiny) hb) (Nat.le_of_eq Nat.pow_succ'.symm)⟩

theorem screen_rates (a : Band.Params) :
    steps (a.screen.n 0) (a.Z^15)≤listTime a ∧ a.screen.listSize≤listTime a ∧
    2*a.screen.n 0+a.screen.n 0*(a.screen.shape 0).n≤listTime a := by
  have hu := factorZ (k:=15) a (Nat.le_refl _)
  have hz : 32≤a.Z^15 := Nat.le_trans (by decide : 32≤16^15)
    (Nat.pow_le_pow_left a.wide _)
  have hn := Nat.le_trans (screen_shapes a).2 (a.power (by decide : 11≤15))
  have hs := Nat.le_trans hu (a.power (by decide : 16≤17))
  have ht : 2*(a.Z^15+1)≤a.Z^17 := by omega
  have hv : 4+2*(a.screen.shape 0).n≤a.Z^17 := by omega
  change 2*a.B*(a.Z^15+1)≤a.B*a.Z^17 ∧ 32*a.B≤a.B*a.Z^17 ∧
    2*(2*a.B)+2*a.B*(a.screen.shape 0).n≤a.B*a.Z^17
  rw [Nat.mul_comm 2 a.B,Nat.mul_assoc,Nat.mul_comm 32]
  refine ⟨Nat.mul_le_mul_left _ ht,Nat.mul_le_mul_left _ (by omega),?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left a.B hv)
  rw [Nat.mul_add,Nat.mul_left_comm 2,←Nat.mul_assoc a.B 2]
  simp only [Nat.mul_assoc]; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {S : I → Deep.Mask}

theorem Scalars.codes (p : Scalars e a) (hv : Bits e (fun i => (a i).d) S) :
    Writes e (fun i => (a i).screen.listSize) (fun i => (a i).screen.codes (S i))
      (fun i => listTime (a i)) (fun i => 16*(a i).Q) := by
  have hc := p.codec (Know.zero _) (fun _ => Nat.zero_le _)
  have hw := p.nat (x:=fun i => (a i).screen.n 0*((a i).screen.shape 0).n)
    (fun i => by rw [screen_eq]; exact Nat.le_trans (a i).dq (a i).QN)
  have ht := hc.initial (p.screenN (Know.zero _)).1 hw
    (hv.resize (fun i => Nat.le_of_eq (screen_eq _)))
  have hu i := sift_length ((a i).screen.n 0) ((a i).screen.shape 0) (S i)
  have hb i : siftLength ((a i).screen.n 0) ((a i).screen.shape 0) (S i)≤5*(a i).Q := by
    apply Nat.le_trans (hu i)
    rw [screen_eq]
    change 2*(2*(a i).B)+(a i).d≤_
    have := (a i).BQ; have := (a i).dq; omega
  apply (ht.mono (u:=fun i => listTime (a i))
    (fun i => (screen_rates (a i)).1)).window p.room p.screenLists (fun _ => stream_end _ _)
  · intro i; have := hb i; have := (screen_shapes (a i)).1; have := (a i).qp; omega
  · intro i; have := hb i; have := (a i).qp; omega
  · exact fun i => Nat.le_trans (hu i) (screen_rates (a i)).2.2
  exact fun i => (screen_rates (a i)).2.1

end RangeMode.AG
