module

public import RangeMode.AgJumpData

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Jump Deep

theorem depth_cost (a : Band.Params) : a.L+1≤a.Z^2 := by
  have hh := factorZ (k:=1) a (n:=a.L) (by rw [Nat.pow_one]; exact LZ a)
  exact Nat.le_trans (by omega : a.L+1≤8*a.L+1) hh

theorem depth_twice (a : Band.Params) : a.L+a.L+1≤a.Z^2 := by
  have hh := factorZ (k:=1) a (n:=a.L) (by rw [Nat.pow_one]; exact LZ a)
  exact Nat.le_trans (by omega : a.L+a.L+1≤8*a.L+1) hh

theorem owner_lt {q : Nat} (hq : 0<q) (t : Nat) (v : Tape) (x : Nat) :
    owner q t v x<q := by
  have := threshold_le q (coarse t v) (x+1)
  unfold owner; omega

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {n q x u : I → Nat} {v : I → Tape}

theorem JumpData.ownerAt (p : JumpData e a n v) (hq : Know e q)
    (he : ∀ i, q i*(a i).t=n i) (hx : Know e x)
    (hw : Word e (fun i => x i+1)) :
    Eval e (fun i => owner (q i) (a i).t (v i) (x i)) (fun i => (a i).Z^5) := by
  have hd := p.sparse hq he
  have ha : Access e q (fun i => coarse (a i).t (v i)) (fun i => (a i).L+1) :=
    ⟨fun hf hj hi => hd.values.get hf hj (fun i => Nat.lt_succ_of_lt (hi i))⟩
  have hn := p.L.add p.L (p.broad (fun i => by
    have := Nat.le_trans (LZ (a i)) (ZN _); omega))
  have hv : Word e (fun i => 2^((a i).L+(a i).L+1)) :=
    p.word (fun i => within (by have := large (a i); omega))
  have hh (i) : q i≤2^((a i).L+(a i).L) := by
    rw [Nat.pow_add,←Nat.pow_two]; exact hd.widthN _
  have h := lower_bound p.room hn hv hq hh ha (fun i => (hd.row i).mono)
    (hx.add p.room.one hw)
  exact (h.sub (p.room.one.eval _)).mono (fun i =>
    step_by (a i) (depth_twice _) (depth_cost _))

theorem JumpData.sectionAt (p : JumpData e a n v) (he : ∀ i, q i*(a i).t=n i)
    (hu : Know e u) (hl : ∀ i, u i<q i) :
    JumpData e a (fun i => (a i).t) (fun i => piece (a i).t (v i) (u i)) := by
  have ht (i) := Nat.le_trans (a i).tiny (ZN _)
  refine ⟨p.toScalars,p.t,fun i => Nat.le_trans (ht i) (Nat.le_self_pow (by decide) _),
    fun i => (p.row i).piece _ _,⟨?_⟩⟩
  intro J g f j hf hj hi
  have hg := p.pull hf
  have hb (i) : u (f i)*(a (f i)).t+j i ≤ n (f i) := by
    rw [←he]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (hl _))
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (hi i)) _
  have hd := (((hu.pull hf).addr.mul hg.t.addr hg.room).add hj.addr hg.room).know
    (hg.square (fun i => Nat.le_trans (hb i) (p.widthN _)))
  exact p.values.get hf hd (fun i => Nat.lt_succ_of_le (hb i))

theorem JumpData.rise (p : JumpData e a n v) :
    Access e n (fun i j => bit (change (v i) j)) (fun i => (a i).L+1) := by
  constructor
  intro J g f j hf hj hi
  have hg := p.pull hf
  have h₁ := p.values.get hf hj (fun i => Nat.lt_succ_of_lt (hi i))
  have h₂ := p.values.get hf (hj.add hg.room.one
    (hg.square fun i => Nat.le_trans (hi i) (p.widthN _))) (fun i => Nat.succ_lt_succ (hi i))
  exact Test.lt hg.room h₁ h₂

theorem JumpData.mask (p : JumpData e a (fun i => (a i).t) v) :
    Eval e (fun i => maskWord (a i).t (change (v i))) (fun i => (a i).Z^4) :=
  (p.rise.pack p.room p.t p.room.two
    (fun _ _ _ => Nat.lt_succ_of_le (bit_le _)) (p.word (fun _ => z_small _))).mono
    (fun i => step_raise (twoZ _) (a i).tiny (depth_cost _))

end RangeMode.AG
