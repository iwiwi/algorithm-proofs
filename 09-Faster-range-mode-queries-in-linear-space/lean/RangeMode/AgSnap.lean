module

public import RangeMode.AgBounds

@[expose] public section

namespace RangeMode.AG
open RAM Probe

def Cursor.regs (q : Cursor) : Tape
  | 0 => (q).t
  | 1 => (q).s
  | 2 => (q).off
  | 3 => (q).code
  | 4 => (q).stride
  | 5 => (q).i
  | 6 => (q).j
  | 7 => bit (q).neg
  | 8 => (q).rank
  | _ => 0

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {q u : I → Cursor} {t : I → Nat}

structure Snap (e : Env I) (q : I → Cursor) : Prop where
  t : Know e (fun r => (q r).t)
  s : Know e (fun r => (q r).s)
  off : Know e (fun r => (q r).off)
  code : Know e (fun r => (q r).code)
  stride : Know e (fun r => (q r).stride)
  i : Know e (fun r => (q r).i)
  j : Know e (fun r => (q r).j)
  neg : Know e (fun r => bit (q r).neg)
  rank : Know e (fun r => (q r).rank)

theorem Snap.pull (h : Snap e q) (hf : Refines e g f) :
    Snap g (fun i => q (f i)) :=
  ⟨h.t.pull hf,
    h.s.pull hf,
    h.off.pull hf,
    h.code.pull hf,
    h.stride.pull hf,
    h.i.pull hf,
    h.j.pull hf,
    h.neg.pull hf,
    h.rank.pull hf⟩

abbrev SnapEval (e : Env I) (q : I → Cursor) (t : I → Nat) :=
  Tuple e 9 (fun i => (q i).regs) t

theorem SnapEval.mk
    (ht : Eval e (fun r => (q r).t) t)
    (hs : Eval e (fun r => (q r).s) t)
    (hoff : Eval e (fun r => (q r).off) t)
    (hcode : Eval e (fun r => (q r).code) t)
    (hstride : Eval e (fun r => (q r).stride) t)
    (hi : Eval e (fun r => (q r).i) t)
    (hj : Eval e (fun r => (q r).j) t)
    (hneg : Eval e (fun r => bit (q r).neg) t)
    (hrank : Eval e (fun r => (q r).rank) t) :
    SnapEval e q t := by
  intro j hpos
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ht
  · exact hs
  · exact hoff
  · exact hcode
  · exact hstride
  · exact hi
  · exact hj
  · exact hneg
  · exact hrank

theorem Snap.eval (h : Snap e q) (t : I → Nat) : SnapEval e q t :=
  SnapEval.mk (h.t.eval t)
    (h.s.eval t)
    (h.off.eval t)
    (h.code.eval t)
    (h.stride.eval t)
    (h.i.eval t)
    (h.j.eval t)
    (h.neg.eval t)
    (h.rank.eval t)

theorem Snap.of_regs (h : ∀ j<9, Know e (fun i => (q i).regs j)) : Snap e q :=
  ⟨h 0 (by decide),
    h 1 (by decide),
    h 2 (by decide),
    h 3 (by decide),
    h 4 (by decide),
    h 5 (by decide),
    h 6 (by decide),
    h 7 (by decide),
    h 8 (by decide)⟩

theorem SnapEval.congr (h : SnapEval e q t) (he : ∀ i, q i=u i) :
    SnapEval e u t := funext he ▸ h

theorem SnapEval.pull (h : SnapEval e q t) (hf : Refines e g f) :
    SnapEval g (fun i => q (f i)) (fun i => t (f i)) :=
  fun j hj => (h j hj).pull hf

theorem SnapEval.letVal {x : I → Nat} (hx : Eval e x t)
    (k : ∀ {g : Env I}, Refines e g id → Know g x → SnapEval g q t) : SnapEval e q t :=
  fun j hj => hx.letVal (fun hf hy => k hf hy j hj)

theorem SnapEval.split {x y : I → Nat} (hx : Know e x) (hy : Know e y)
    (hl : SnapEval (e.cut (fun i => x i ≤ y i)) (fun j => q j.val) (fun j => t j.val))
    (hr : SnapEval (e.cut (fun i => y i < x i)) (fun j => q j.val) (fun j => t j.val)) :
    SnapEval e q t := fun j hj => Eval.casesLE hx hy (hl j hj) (hr j hj)

end RangeMode.AG
