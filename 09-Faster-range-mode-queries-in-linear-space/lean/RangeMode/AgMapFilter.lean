module

public import RangeMode.AgCodecTable

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

theorem flat_mask (S : Deep.Mask) (v : Tape) (n : Nat) :
    flat n (fun i => chooseOne (S i) (v i))=((List.range n).filter S).map v := by
  unfold flat
  generalize List.range n=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih,List.filter_cons,chooseOne]
    cases S x <;> simp

variable {I : Type} {e : Env I} {n t s x : I → Nat} {b : I → Bool}
  {S : I → Deep.Mask} {v : I → Tape}

theorem Produces.ifTrue (hb : Test e b t) (hx : Eval e x t) :
    Produces e (fun i => chooseOne (b i) (x i)) t s := by
  unfold Produces
  apply Writes.pin (show Eval e (fun i => bit (b i)) t from hb)
  intro J g f hf hh
  apply Writes.pin (hx.pull hf)
  intro K l u hu hk
  exact (Produces.one (b:=fun i => b (f (u i))) (hh.pull hu) hk).mono (fun _ => Nat.zero_le _)

theorem Produces.masked (hn : Know e n)
    (hb : Access e n (fun i j => bit (S i j)) t) (hv : Access e n v t) :
    Produces e (fun i => ((List.range (n i)).filter (S i)).map (v i))
      (fun i => steps (n i) (t i)) s := by
  have hp := Produces.flat (s:=s) (v:=fun i j => chooseOne (S i j) (v i j))
    (τ:=fun i _ => t i) hn
    (fun {_ _ f j} hf hj hi => Produces.ifTrue (b:=fun k => S (f k) (j k))
      (hb.get hf hj hi) (hv.get hf hj hi))
  exact (hp.congr (fun _ => flat_mask ..)).mono (fun i => by
    rw [total_const,steps,Nat.mul_succ,Nat.add_comm]; exact Nat.le_refl _)

end RangeMode.AG
