module

public import RangeMode.AgPrefixSum

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Jump Thin

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {A : I → List Nat} {a : I → Band.Params} {k n m s : I → Nat} {v : I → Tape}

structure JumpData (e : Env I) (a : I → Band.Params) (n : I → Nat) (data : I → Tape) : Prop
    extends Scalars e a where
  known : Know e n
  widthN : ∀ i, n i≤(a i).N^2
  row : ∀ i, BoundedRow (data i) (a i).N
  values : Access e (fun i => n i+1) data (fun i => (a i).L+1)

theorem JumpData.pull (p : JumpData e a n v) (hf : Refines e g f) :
    JumpData g (fun i => a (f i)) (fun i => n (f i)) (fun i => v (f i)) :=
  ⟨p.toScalars.pull hf,p.known.pull hf,fun _ => p.widthN _,fun _ => p.row _,p.values.pull hf⟩

theorem JumpData.sparse (p : JumpData e a n v) (hm : Know e m)
    (he : ∀ i, m i*(a i).t=n i) :
    JumpData e a m (fun i => coarse (a i).t (v i)) := by
  have hb (i) : m i≤n i := Nat.le_trans (Nat.le_mul_of_pos_right _ (a i).tp)
    (Nat.le_of_eq (he i))
  refine ⟨p.toScalars,hm,fun i => Nat.le_trans (hb i) (p.widthN _),
    fun i => (p.row i).coarse _,⟨?_⟩⟩
  intro J g f j hf hj hi
  have hl (i) : j i*(a (f i)).t ≤ n (f i) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (hi i))) (Nat.le_of_eq (he _))
  exact p.values.get hf (hj.mul (p.t.pull hf) ((p.pull hf).square fun i =>
    Nat.le_trans (hl i) (p.widthN _))) (fun i => Nat.lt_succ_of_le (hl i))

structure Cumulative (e : Env I) (a : I → Band.Params) (A : I → List Nat) : Prop
    extends Palette e a A where
  totals : Cached e (fun i => (a i).d+1) (fun i j => (sums (a i) (A i) j : Int))

theorem Cumulative.pull (p : Cumulative e a A) (hf : Refines e g f) :
    Cumulative g (fun i => a (f i)) (fun i => A (f i)) :=
  ⟨p.toPalette.pull hf,p.totals.pull hf⟩

theorem Cumulative.flat (p : Cumulative e a A) :
    JumpData e a (fun i => (a i).d*(a i).Q) (fun i => stream (a i) (A i)) := by
  have hw (i) : (a i).d*(a i).Q ≤ (a i).N^2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_trans (a i).dq (a i).QN) (a i).QN
  have hs (i) := (stream_rows (p.link i)).bounded
  have hb (i j) : stream (a i) (A i) j≤(a i).N :=
    Nat.le_trans ((hs i).cap j) (Nat.le_trans (capacity_le _ _) (Nat.le_of_lt (link_small (p.link i))))
  refine ⟨p.toScalars,p.d.mul p.Q (p.square hw),hw,fun i => ⟨(hs i).mono,hb i⟩,⟨?_⟩⟩
  intro J g f j hf hj hi
  have h := p.pull hf
  have hk := hj.div h.Q
  have hd (i) : j i/(a (f i)).Q<(a (f i)).d+1 := by
    rw [Nat.div_lt_iff_lt_mul (a (f i)).qp,Nat.succ_mul]
    exact Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (hi i)) (Nat.lt_add_of_pos_right (a (f i)).qp)
  have ht := h.totals.at (r:=fun i => sums (a (f i)) (A (f i))) hk hd
  exact (ht.eval _).add (h.counts hk (hj.mod h.Q)
    (fun i => Nat.le_of_lt (Nat.mod_lt _ (a (f i)).qp))) (h.nat (fun i => hb _ _))

end RangeMode.AG
