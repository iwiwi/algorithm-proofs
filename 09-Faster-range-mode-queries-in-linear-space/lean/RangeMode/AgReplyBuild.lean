module

public import RangeMode.AgTransitionBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Pass Format)
open Probe

def answerSpan (z : Pass) (n : Nat) := n*z.p.n+3*z.p.n

theorem answer_in {n g : Nat} (z : Pass) (hg : g<n) (c i : Nat) :
    g*z.p.n+z.p.elem c i<answerSpan z n :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hg)) (elem_le ..)

variable {I : Type} {e : Env I} {a : I → Band.Params} {z : I → Pass}
  {v : I → Tape} {x y b c s u k n t : I → Nat}

theorem Transformer.value (p : Transformer e a z) (hv : Access e (fun i => answerSpan (z i) (n i)) v t)
    (hw : Word e (fun i => answerSpan (z i) (n i))) (ht : ∀ i, (a i).Z^3≤t i)
    (hx : Know e x) (hi : ∀ i, x i<n i) (hc : Know e c) (hk : Know e k)
    (hl : ∀ i, k i<(z i).p.a) :
    Eval e (fun i => if k i<(z i).p.len (c i) then
        v i (x i*(z i).p.n+(z i).p.elem (c i) (k i))%(z i).base else 0) t := by
  have hm := hx.mul p.before.n (hw.le (fun i =>
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (hi i))) (Nat.le_add_right ..)))
  have hh i := answer_in (z i) (hi i) (c i) (k i)
  have ha := (hm.eval t).add ((p.before.elem hc hk hl).mono ht)
    (hw.le (fun i => Nat.le_of_lt (hh i)))
  have hd := (hv.index ha hh).mod (p.base.eval _)
  apply Eval.casesLE (p.before.len hc) hk
  · apply ((Know.zero _).eval _).congr
    intro i; rw [ite_eq_right (Nat.not_lt_of_le i.property)]
  apply (hd.cut _).congr
  intro i; rw [ite_eq_left i.property]

theorem Transformer.answer (p : Transformer e a z) (hv : Access e (fun i => answerSpan (z i) (n i)) v t)
    (hw : Word e (fun i => answerSpan (z i) (n i))) (ht : ∀ i, (a i).Z^3≤t i)
    (hb : Word e (fun i => (z i).replies))
    (hx : Know e x) (hi : ∀ i, x i<n i) (hc : Know e c) :
    Eval e (fun i => (z i).reply (v i) (x i) (c i)) (fun i => steps (z i).p.a (t i)) := by
  apply Access.pack (v:=fun i k => if k<(z i).p.len (c i) then
    v i (x i*(z i).p.n+(z i).p.elem (c i) k)%(z i).base else 0)
    _ p.before.room p.before.slots p.base _ hb
  rotate_left
  · intro i k _; split
    · exact Nat.mod_lt _ (z i).hb
    exact (z i).hb
  exact ⟨fun hf hk hl => (p.pull hf).value (hv.pull hf) (hw.pull hf) (fun _ => ht _)
    (hx.pull hf) (fun _ => hi _) (hc.pull hf) hk hl⟩

theorem Transformer.answers (p : Transformer e a z)
    (hv : Access e (fun i => answerSpan (z i) (n i)) v t)
    (hw : Word e (fun i => answerSpan (z i) (n i))) (ht : ∀ i, (a i).Z^3≤t i)
    (hb : Word e (fun i => (z i).replies)) (hn : Know e n) (s : I → Nat) :
    Prints e (fun i => n i*(z i).p.size) (fun i => (z i).answers (v i))
      (fun i => steps (z i).p.a (t i)) s := by
  have hp i : 0<steps (z i).p.a (t i) := Nat.mul_pos (z i).p.ha (Nat.succ_pos _)
  apply Prints.grid (w:=fun i x c => ((z i).reply (v i) x c : Int)) hn
    (fun i => (z i).p.sp) hp
  intro J g f x hf hx hi
  apply Prints.nat (p.before.size.pull hf) (fun _ => hp _)
  exact ⟨fun hg hc _ => (p.pull (hf.trans hg)).answer (hv.pull (hf.trans hg))
    (hw.pull (hf.trans hg)) (fun _ => ht _) (hb.pull (hf.trans hg))
    (hx.pull hg) (fun _ => hi _) hc⟩

end RangeMode.AG
