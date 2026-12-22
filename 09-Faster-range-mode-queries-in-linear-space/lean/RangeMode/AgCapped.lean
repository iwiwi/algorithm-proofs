module

public import RangeMode.AgRun

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe
variable {I : Type} {e : Env I} {x y n : I → Nat} {u : I → Tape}

theorem Addr.congr (h : Addr e x) (he : ∀ i, x i=y i) : Addr e y := (funext he : x=y) ▸ h

theorem Addr.literal (he : Room e) (n : Nat) : Addr e (fun _ => n) := by
  induction n with
  | zero => exact (Know.zero e).addr
  | succ n ih => exact ih.add he.one.addr he

theorem Addr.powNat (h : Addr e x) (he : Room e) (n : Nat) : Addr e (fun i => x i^n) := by
  induction n with
  | zero => exact he.one.addr
  | succ n ih => exact (ih.mul h he).congr (fun _ => (Nat.pow_succ ..).symm)

theorem Addr.exp (h : Addr e x) (he : Room e) : Addr e (fun i => 2^x i) := by
  have hy : Know e (fun i => min (x i) (top e i)) := h
  have ht := he.top.shr hy
  unfold Addr
  apply Know.casesLE ht (Know.zero _)
  · apply (he.top.cut _).congr
    intro i; dsimp [Env.cut,Env.on]
    apply Eq.symm
    apply Nat.min_eq_right
    apply Nat.le_of_not_gt
    intro hx
    have hm := Nat.pow_le_pow_right (by decide : 0<2) (Nat.min_le_left (x i.val) (top e i.val))
    have hh := Nat.div_pos (Nat.le_trans hm (Nat.le_of_lt hx)) (Nat.pow_pos (by decide))
    exact Nat.not_le.mpr hh i.property
  have hc : ∀ i : Subtype (fun j => 0<top e j / 2^min (x j) (top e j)),
      2^x i.val ≤ top e i.val ∧ min (x i.val) (top e i.val)=x i.val := by
    intro i
    have hm := Nat.le_of_not_gt (fun hl => Nat.ne_of_gt i.property (Nat.div_eq_of_lt hl))
    have hh : min (x i.val) (top e i.val)<top e i.val :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self hm
    have hx : min (x i.val) (top e i.val)=x i.val := by omega
    rw [hx] at hm; exact ⟨hm,hx⟩
  apply Know.congr (Know.pow (hy.cut _) (fun i => by
    change 2^min (x i.val) (top e i.val)<2^(e.a i.val).w
    rw [(hc i).2]; have := (hc i).1; unfold top at this
    have := he.width i.val; omega))
  intro i; dsimp; rw [(hc i).2,Nat.min_eq_left (hc i).1]

theorem Addr.sum (he : Room e) (hn : Know e n)
    (hu : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) → Addr g (fun i => u (f i) (j i))) :
    Eval e (fun i => min (total (n i) (u i)) (top e i)) n := by
  let a := fun i j => min (total j (u i)) (top e i)
  have hh : Eval e (fun i => a i (n i)) (fun i => steps (n i) 0) := by
    apply sweep (a:=a) he hn ((Know.zero _).congr (by simp [a,total]))
    intro J g f j hf hj hi hx
    have hl : Addr g (fun i => total (j i) (u (f i))) := by
      unfold Addr; apply hx.congr
      intro i; simp [top,a,hf.same]
    have hs := hl.add (hu hf hj hi) (he.pull hf)
    unfold Addr at hs
    apply hs.congr; intro i; simp [a,total,top,hf.same]
  exact hh.mono (by simp [steps])

end RangeMode.AG
