module

public import RangeMode.AgWriteList

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def chooseOne (p : Bool) (x : Nat) : List Nat := if p then [x] else []

theorem choose_flat (p : Nat → Bool) (xs : List Nat) :
    flat xs.length (fun j => chooseOne (p (nth xs j)) (nth xs j))=xs.filter p := by
  rw [flat_list xs (fun k => chooseOne (p k) k)]
  induction xs with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,List.filter_cons,ih,chooseOne]; split <;> rfl

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {x y : I → List Nat}
  {p : I → Nat → Bool} {n m z s t u : I → Nat} {b : I → Bool}

theorem Produces.one (hb : Flag e b) (hn : Know e n) :
    Produces e (fun i => chooseOne (b i) (n i)) (fun _ => 0) s := by
  let xs := fun i => chooseOne (b i) (n i)
  have hl : Know e (fun i => (xs i).length) :=
    Know.congr hb (by intro i; simp [bit,xs,chooseOne]; split <;> rfl)
  have hr : RandomList e xs := by
    refine ⟨hl,⟨?_⟩⟩
    intro J g f j hf _ hi
    apply (hn.pull hf).congr
    intro i
    have ht := hi i; unfold xs chooseOne at *
    split at ht
    · rename_i he; rw [ite_eq_left he]
      rw [show j i=0 by simp at ht; omega]; rfl
    simp at ht
  apply hr.produce.atTime 2
  intro i; unfold xs chooseOne; split <;> simp

theorem RandomList.filter (hx : RandomList e x)
    (test : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i∈x (f i)) →
      Flag g (fun i => p (f i) (j i))) :
    Produces e (fun i => (x i).filter (p i)) (fun i => (x i).length) s := by
  let v := fun i j => chooseOne (p i (nth (x i) j)) (nth (x i) j)
  suffices h : Produces e (fun i => flat (x i).length (v i))
      (fun i => (x i).length+total (x i).length (fun _ => 0)) s from by
    simpa only [v,choose_flat,total_const,Nat.mul_zero,Nat.add_zero] using h
  apply Produces.flat (τ:=fun _ _ => 0) hx.1
  intro J g f j hf hj hi
  have hk := (hx.pull hf).cell hj hi
  exact Produces.one (test hf hk (fun i => by rw [nth_in (hi i)]; exact List.getElem_mem _)) hk

theorem RandomList.naturals (hn : Know e n) : RandomList e (fun i => List.range (n i)) := by
  refine ⟨hn.congr (by simp),⟨?_⟩⟩
  intro J g f j _ hj hi
  exact hj.congr (fun i => by rw [nth_in (hi i),List.getElem_range])

end RangeMode.AG
