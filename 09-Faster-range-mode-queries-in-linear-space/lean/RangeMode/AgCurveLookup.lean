module

public import RangeMode.AgCurveBits

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Contour Probe Packed

def owner (f : Tape) (w g j : Nat) := threshold g (fun b => offset f w (b+1)) (j+1)

theorem owner_spec {g b : Nat} (f : Tape) (w j : Nat) (hb : b<g) :
    owner f w g j≤b ↔ j<offset f w (b+1) :=
  threshold_spec (fun _ _ h => ordered f w (Nat.succ_le_succ h)) hb _

theorem owner_pos {g j w : Nat} {f : Tape} (hb : owner f w g j<g) :
    offset f w (owner f w g j)≤j ∧ j<offset f w (owner f w g j+1) := by
  refine ⟨?_,(owner_spec _ _ _ hb).mp (Nat.le_refl _)⟩
  generalize hx : owner f w g j=b at *
  cases b with
  | zero => exact Nat.zero_le _
  | succ b =>
    have he := owner_spec f w j (Nat.lt_of_succ_lt hb)
    rw [hx] at he
    omega

theorem payload_pad {g j w : Nat} {f : Tape} (hb : g≤owner f w g j) :
    Contour.payload f w g j=0 := by
  cases g with
  | zero => rfl
  | succ g =>
    have he := owner_spec f w j (Nat.lt_succ_self g)
    have := ordered f w (Nat.le_succ g)
    simp only [Nat.succ_eq_add_one] at *
    simp only [Contour.payload]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

def payloadEntry (f : Tape) (w g j : Nat) :=
  let b := owner f w g j
  if b<g then lowWord f w b (j-offset f w b) else 0

theorem payload_eq (g w j : Nat) (f : Tape) :
    (payloadEntry f w g j : Int)=Contour.payload f w g j := by
  unfold payloadEntry
  dsimp only
  split
  · rename_i hb
    obtain ⟨ha,hc⟩ := owner_pos hb
    rw [plus] at hc
    have he := payload_at f w hb
      (by omega : j-offset f w (owner f w g j)<width f w (owner f w g j))
    rw [Nat.add_sub_of_le ha] at he
    exact he.symm
  · rename_i hb; exact (payload_pad (Nat.le_of_not_lt hb)).symm

variable {I : Type} {e : Env I} {a : I → Band.Params} {g j : I → Nat} {f : I → Tape}

theorem Curve.findGroup (p : Curve e a g f)
    (hc : Cached e (fun i => g i+1) (fun i k => (offset (f i) (a i).t k : Int)))
    (hj : Know e j) (hi : ∀ i, j i<2*g i) :
    Eval e (fun i => owner (f i) (a i).t (g i) (j i)) (fun i => (a i).Z^2) := by
  have hh : Access e g (fun i k => offset (f i) (a i).t (k+1)) (fun _ => 0) :=
    ⟨fun hf hk hl => (hc.pull hf).at
      (hk.add (p.room.one.pull hf) ((p.pull hf).nat (fun i => Nat.le_trans (hl i)
        ((p.pull hf).gN i)))) (fun i => Nat.succ_lt_succ (hl i))⟩
  have hx := hj.add p.room.one (p.broad (fun i => by have := hi i; have := p.gN i; omega))
  apply (lower_bound p.room p.L p.logBits p.count p.gN hh
    (fun _ _ _ h => ordered _ _ (Nat.succ_le_succ h)) hx).mono
  intro i; simp only [steps,Nat.zero_add,Nat.mul_one]; exact depth_cost _

theorem Curve.entry (p : Curve e a g f)
    (hc : Cached e (fun i => g i+1) (fun i k => (offset (f i) (a i).t k : Int)))
    (hj : Know e j) (hi : ∀ i, j i<2*g i) :
    Eval e (fun i => payloadEntry (f i) (a i).t (g i) (j i)) (fun i => (a i).Z^2) := by
  apply (p.findGroup hc hj hi).letVal
  intro l hh hb
  apply Eval.casesLE (p.count.pull hh) hb
  · apply ((Know.zero _).eval _).congr
    intro i; exact (ite_eq_right (Nat.not_lt_of_le i.property)).symm
  let P i := owner (f i) (a i).t (g i) (j i)<g i
  have hf := hh.trans (l.on_refines (Subtype.val (p:=P)))
  have hr := (hj.pull hf).sub ((hc.pull hf).at (hb.cut P)
    (fun i => Nat.lt_succ_of_lt i.property))
  apply ((p.pull hf).low (hb.cut P) (fun i => i.property) hr _).congr
  · intro i; exact (ite_eq_left i.property).symm
  intro i
  obtain ⟨ha,hc'⟩ := owner_pos (show owner (f i.val) (a i.val).t (g i.val) (j i.val)<_ from i.property)
  rw [plus] at hc'
  simp only [id]; omega

end RangeMode.AG
