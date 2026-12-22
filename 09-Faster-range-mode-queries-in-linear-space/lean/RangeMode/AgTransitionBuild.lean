module

public import RangeMode.AgPackFill

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Pass Format Acc)

theorem replyPos (z : Pass) : 0<z.replies := Nat.pow_pos z.hb
theorem tailPos (z : Pass) : 0<z.tailSize := Nat.mul_pos (replyPos z) (by decide)
theorem resultPos (z : Pass) : 0<z.resultSize := Nat.mul_pos (replyPos z) (tailPos z)
theorem piecePos (z : Pass) : 0<z.pieceSize := Nat.mul_pos z.p.sp (resultPos z)
theorem linePos (z : Pass) : 0<z.lineSize := Nat.mul_pos z.q.sp (piecePos z)

variable {I : Type} {e : Env I} {a : I → Band.Params} {z : I → Pass}
  {x y b c s u k : I → Nat}

theorem Transformer.transition (p : Transformer e a z) (hb : Know e b)
    (hh : ∀ i, b i<(z i).q.size) (hc : Know e c)
    (hl : ∀ i, c i<(z i).p.size) (hx : Know e x) (hy : Know e y)
    (hs : Know e s) (hu : ∀ i, s i<2) :
    Writes e (fun _ => 4) (fun i => ((z i).transition (s i) (b i) (c i) (x i) (y i)).record)
      (fun i => (a i).Z^5) (fun i => 8*(a i).Z) := by
  have ht := p.merge hb hh hc hl hx hy hs hu (fun _ => 0)
  have hlen i := merged_length (z i) (hh i) (hl i) (s i) (x i) (y i)
  have hr i := Nat.le_trans (hlen i) (Nat.mul_le_mul_left 3 (p.after.tZ i))
  simp only [Nat.pow_one] at hr
  apply Writes.usingTable ht (b:=fun _ => 0)
  · intro i; have := hr i; dsimp only; omega
  · intro i; have := hr i; have := (a i).wide; dsimp only; omega
  · intro i
    have ht := factorZ (k:=1) (a i) (Nat.le_refl _)
    rw [Nat.pow_one] at ht
    exact Nat.le_trans (Nat.le_trans (hr i) (Nat.le_trans (by omega : 3*(a i).Z≤8*(a i).Z+1) ht))
      ((a i).power (by decide))
  · intro i; exact Nat.le_trans (by simpa using (Nat.le_trans (by decide : 4≤16) (a i).wide) :
      4≤(a i).Z) (Nat.le_self_pow (by decide) _)
  intro J g f hf hm
  exact (((p.after.pull hf).fill 2 (by decide) hm.list
    (fun _ => hlen _)).record (p.before.room.pull hf) _).mono
      (fun i => (a (f i)).power (by decide))

theorem Transformer.table (p : Transformer e a z) :
    Prints e (fun i => (z i).cells) (fun i => (z i).table)
      (fun i => (a i).Z^5) (fun i => 8*(a i).Z) := by
  unfold Pass.table Pass.cells
  apply Prints.grid p.before.room.two (fun _ => linePos _) (fun _ => Nat.pow_pos (Band.Params.zp _))
  intro J g f s hf hs ho
  apply Prints.grid (m:=fun i => (z (f i)).pieceSize) (p.after.size.pull hf)
    (fun _ => piecePos _) (fun _ => Nat.pow_pos (Band.Params.zp _))
  intro K l u b hu hb hh
  have hl := hf.trans hu
  apply Prints.grid (m:=fun i => (z (f (u i))).resultSize) (p.before.size.pull hl)
    (fun _ => resultPos _) (fun _ => Nat.pow_pos (Band.Params.zp _))
  intro L r v c hv hc hi
  have hr := hl.trans hv
  apply Prints.grid (m:=fun i => (z (f (u (v i)))).tailSize) (p.replies.pull hr)
    (fun _ => tailPos _) (fun _ => Nat.pow_pos (Band.Params.zp _))
  intro D t w x hw hx _
  have ht := hr.trans hw
  apply Prints.grid (m:=fun _ => 4) (p.replies.pull ht)
    (fun _ => (by decide : 0<4)) (fun _ => Nat.pow_pos (Band.Params.zp _))
  intro E d j y hj hy _
  exact Prints.make ((p.pull (ht.trans hj)).transition
    (hb.pull (hv.trans (hw.trans hj))) (fun _ => hh _) (hc.pull (hw.trans hj))
    (fun _ => hi _) (hx.pull hj) hy (hs.pull (hu.trans (hv.trans (hw.trans hj))))
    (fun _ => ho _)) (fun _ => (by decide : 0<4))

end RangeMode.AG
