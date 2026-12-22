module

public import RangeMode.AgAppend

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y z : I → Int} {n m s t u j : I → Nat} {v w : I → Mem} {r τ : I → Tape}

structure Signed (e : Env I) (x : I → Int) (t : I → Nat) : Prop where
  abs : Eval e (fun i => (x i).natAbs) t
  neg : Eval e (fun i => sign (x i)) t

theorem Signed.ofNat (h : Eval e n t) : Signed e (fun i => (n i : Int)) t :=
  ⟨h,((Know.zero e).eval _).congr (by intro i; simp [sign])⟩

theorem Signed.congr (h : Signed e x t) (he : ∀ i, x i=y i) : Signed e y t :=
  funext he ▸ h

theorem Signed.mono (h : Signed e x t) (he : ∀ i, t i≤u i) : Signed e x u :=
  ⟨h.abs.mono he,h.neg.mono he⟩

theorem Signed.pull (h : Signed e x t) (hf : Refines e g f) :
    Signed g (fun j => x (f j)) (fun j => t (f j)) :=
  ⟨h.abs.pull hf,h.neg.pull hf⟩

theorem Integer.signed (h : Integer e x) (he : Room e) (t : I → Nat) : Signed e x t := by
  refine ⟨((h.pos.max h.neg).eval _).congr ?_,
    ((h.neg.eqIf (Know.zero _) (Know.zero _) he.one).eval _).congr ?_⟩
  · intro i; omega
  intro i; unfold sign; split <;> split <;> omega

theorem Signed.word (h : Signed e x t) (he : Room e) (hj : Know e j) :
    Eval e (fun i => if j i%2=0 then (x i).natAbs else sign (x i)) t := by
  apply Eval.casesLE (hj.mod he.two) (Know.zero _)
  · exact (h.abs.cut _).congr (fun p => (ite_eq_left (Nat.eq_zero_of_le_zero p.property)).symm)
  exact (h.neg.cut _).congr (fun p => (ite_eq_right (Nat.ne_of_gt p.property)).symm)

theorem total_double (n : Nat) (t : Tape) :
    total (2*n) (fun j => t (j/2))=2*total n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,total,total,ih,total]
    rw [show (2*n+1)/2=n by omega,show (2*n)/2=n by omega]; omega

theorem Writes.each (hn : Know e n)
    (cell : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Signed g (fun i => v (f i) (j i)) (fun i => τ (f i) (j i))) :
    Writes e n v (fun i => n i+total (n i) (τ i)) s := by
  intro J g f l h d hf hz
  have hk := hn.pull hf
  have hr := hz.region (hz.prefix.two.mul hk (hz.sized (by intro i; omega)))
    (fun _ => Nat.le_add_right ..)
  apply hz.finalize hk
  apply (hr.tabulate (v:=fun i => coded (v (f i))) (τ:=fun i j => τ (f i) (j/2)) _).atTime 2
  · intro i; rw [total_double]; dsimp only; omega
  constructor
  intro K a b j hb hj hi
  have he := hz.prefix.pull hb
  have hh : ∀ i, j i/2<n (f (b i)) := by
    intro i; have hx : j i<2*n (f (b i)) := hi i; omega
  exact (cell (hf.trans hb) (hj.div he.two) hh).word he hj

theorem Writes.batch (hn : Know e n)
    (cell : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Signed g (fun i => v (f i) (j i)) (fun i => t (f i))) :
    Writes e n v (fun i => steps (n i) (t i)) s := by
  apply (Writes.each (τ:=fun i _ => t i) hn cell).mono
  intro i; rw [steps,total_const,Nat.mul_succ]; omega

theorem Writes.nat (hn : Know e n) (hv : Access e n r t) :
    Writes e n (fun i j => (r i j : Int)) (fun i => steps (n i) (t i)) s :=
  Writes.batch hn (fun hf hj hi => Signed.ofNat (hv.get hf hj hi))

theorem Writes.constant (hn : Know e n) (hv : Access e n r (fun _ => 0)) :
    Writes e n (fun i j => (r i j : Int)) n s :=
  (Writes.nat hn hv).mono (fun _ => Nat.le_of_eq (Nat.mul_one _))

end RangeMode.AG
