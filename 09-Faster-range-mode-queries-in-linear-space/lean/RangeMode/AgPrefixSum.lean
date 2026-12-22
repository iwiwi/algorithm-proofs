module

public import RangeMode.AgAggregate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Ladder Thin

def stream (a : Band.Params) (A : List Nat) :=
  Jump.flat a.Q (a.common.P A)
def sums (a : Band.Params) (A : List Nat) :=
  Jump.offset a.Q (a.common.P A)
def capacity (a : Band.Params) (A : List Nat) := sums a A a.d

theorem stream_rows {a : Band.Params} {A : List Nat} (h : Fine.Linked Bulk.standard A.length a) :
    Jump.MatrixRows a.d a.Q (a.common.P A) := by
  rw [←a.eq_q,←a.eq_d]
  apply Base.rows
  change A.length<a.common.Q*a.common.B
  rw [a.covered,a.QB]; exact link_small h

theorem capacity_le (a : Band.Params) (A : List Nat) : capacity a A≤A.length := by
  unfold capacity sums
  rw [←a.eq_q,←a.eq_d]
  exact Base.extent _ _

theorem sum_le {a : Band.Params} {A : List Nat} (h : Fine.Linked Bulk.standard A.length a) (k : Nat) :
    sums a A k ≤ A.length := by
  apply Nat.le_trans _ (capacity_le a A)
  rcases Nat.le_total k a.d with hi|hi
  · exact Jump.offset_mono _ _ hi
  exact Nat.le_of_eq ((stream_rows h).beyond hi)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {A : I → List Nat} {a : I → Band.Params} {k x y s : I → Nat}

theorem Palette.counts (p : Palette e a A) (hk : Know e k) (hx : Know e x)
    (hi : ∀ i, x i≤(a i).Q) :
    Eval e (fun i => (a i).common.P (A i) (k i) (x i)) (fun i => (a i).L+1) :=
  p.entry hk (hx.mul p.B (p.nat (fun i =>
    Nat.le_trans (Nat.mul_le_mul_right _ (hi i)) (Nat.le_of_eq (a i).QB))))

theorem Palette.offset (p : Palette e a A) (hk : Know e k) :
    Eval e (fun i => sums (a i) (A i) (k i)) (fun i => steps (k i) ((a i).L+1)) := by
  have h : Access e k (fun i j => (a i).common.P (A i) j (a i).Q)
      (fun i => (a i).L+1) :=
    ⟨fun hf hj _ => (p.pull hf).counts hj (p.Q.pull hf) (fun _ => Nat.le_refl _)⟩
  exact h.sum p.room hk (p.nat (fun i => Nat.le_trans (sum_le (p.link i) _)
    (Nat.le_of_lt (link_small (p.link i)))))

theorem Palette.dplus (p : Palette e a A) : Know e (fun i => (a i).d+1) :=
  p.d.add p.room.one (p.broad (fun i => by
    have := (a i).dq; have := (a i).QN; have := NN (a i); omega))

theorem sum_rate (a : Band.Params) :
    steps (a.d+1) (steps a.d (a.L+1)) ≤ near a 6 := by
  have hl := LZ a
  have h₁ := Nat.mul_le_mul_left (a.d+1) (Nat.le_trans (show steps a.d (a.L+1)+1≤
    a.d*(a.L+3) by rw [steps,show a.L+1+1=a.L+2 by omega,Nat.mul_succ a.d (a.L+2)]; have := a.dp; omega)
    (Nat.mul_le_mul_left _ (show a.L+3≤2*a.Z by have := a.wide; omega)))
  apply Nat.le_trans h₁
  rw [←Nat.mul_assoc,show 6=4+2 from rfl,←near_add]
  have hh := Nat.mul_le_mul_right a.d (show a.d+1≤2*a.d by have := a.dp; omega)
  have h₂ : (a.d+1)*a.d ≤ 2*near a 4 := by
    apply Nat.le_trans hh
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul a.dq a.dq) (Qsq a))
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₂)
  have hm : 2*(2*a.Z)≤a.Z^2 := by
    rw [Nat.pow_two,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by have := a.wide; omega)
  rw [Nat.mul_comm 2 (near a 4),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hm

theorem Palette.writeSums (p : Palette e a A) (s : I → Nat) :
    Writes e (fun i => (a i).d+1) (fun i j => (sums (a i) (A i) j : Int))
      (fun i => near (a i) 6) s := by
  apply (Writes.nat (t:=fun i => steps (a i).d ((a i).L+1)) p.dplus _).mono (fun _ => sum_rate _)
  constructor
  intro J g f j hf hj hi
  exact ((p.pull hf).offset hj).mono (fun i => steps_le (Nat.le_of_lt_succ (hi i)) (Nat.le_refl _))

end RangeMode.AG
