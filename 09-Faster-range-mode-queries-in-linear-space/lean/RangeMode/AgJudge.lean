module

public import RangeMode.AgBorrow

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

namespace Monitor

def simSpace (q : Program) (U : Nat) := 2*stateSize q U+(2*stateSize q U+1)

def judgeCost (q : Program) (U n t : Nat) :=
  simCost q U (t-1)+simSpace q U+(U+steps n n)

def passed (q : Program) (A : List Nat) (m : Tape) (h t l z : Nat) :=
  result q A m (h+t) l z (trial q A h m t l z)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {A : I → List Nat}
  {q : Program} {d h t l z : I → Nat} {m : I → Tape}

structure Judge (e : Env I) (q : Program) (A : I → List Nat) (m : I → Tape)
    (h t : I → Nat) : Prop
    extends Limits e q h (fun i => h i+t i) (fun i => words 20 (A i).length) where
  clock : Know e t
  array : RandomList e A
  length : Word e (fun i => (A i).length)
  image : Instant e m
  pad : ∀ i x, h i≤x → m i x=0

theorem Judge.pull (p : Judge e q A m h t) (hf : Refines e g f) :
    Judge g q (fun i => A (f i)) (fun i => m (f i)) (fun i => h (f i)) (fun i => t (f i)) :=
  ⟨p.toLimits.pull hf,p.clock.pull hf,p.array.pull hf,p.length.pull hf,p.image.pull hf,
    fun _ => p.pad _⟩

theorem Judge.start (p : Judge e q A m h t) (hl : Know e l) (hz : Know e z) :
    Visible e q (fun i => init [(A i).length,l i,z i,h i] (m i)) := by
  refine ⟨Know.zero _,⟨?_⟩,p.image,fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) (length_le _)⟩
  intro J g f j hf hj _
  have ha := p.pull hf
  apply (hj.eqIf (Know.zero _) ha.array.1 (hj.eqIf ha.room.one (hl.pull hf)
    (hj.eqIf ha.room.two (hz.pull hf) (hj.eqIf (ha.toLimits.lit 3 (by unfold extent; omega))
      ha.store (Know.zero _))))).congr
  intro i
  cases j i with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j => cases j <;> rfl

theorem Judge.run (p : Judge (e.showing d) q A m h t)
    (hg : Zone e d d (fun i => d i+1) (fun i => simSpace q (h i+t i)))
    (hb : ∀ i, e.m i (d i)=0)
    (hl : Know (e.showing d) l) (hz : Know (e.showing d) z)
    (hs : ∀ i, z i≤(A i).length) (hp : ∀ i, l i≤z i) :
    Test e (fun i => passed q (A i) (m i) (h i) (t i) (l i) (z i))
      (fun i => judgeCost q (h i+t i) (A i).length (t i)) := by
  let out i := trial q (A i) (h i) (m i) (t i) (l i) (z i)
  have hw := (p.start hl hz).simulate p.toLimits (p.clock.sub p.room.one)
    (fun i x hx => p.pad i x (by omega))
  refine hg.useEval (n:=fun i => stateSize q (h i+t i))
    (s:=fun i => 2*stateSize q (h i+t i)+1) (v:=fun i => snap q (out i))
    hb p.toLimits.size (by intro i; unfold judgeCost simSpace; omega)
    (hw.mono (by intro i; unfold judgeCost; omega)) ?_
  intro J g f hf hc
  have ha := p.pull hf
  have hv := ha.toLimits.unpack (s:=fun i => out (f i)) hc
    (fun _ => trial_pc ..) (fun i x hx => (tail_play x hx).trans (ha.pad i x (by omega)))
  exact (hv.resultTest ha.toLimits ha.array ha.length ha.image
    (hl.pull hf) (hz.pull hf) (fun _ => hs _) (fun _ => hp _)).bit.mono
      (fun _ => Nat.le_add_left ..)

end Monitor

end RangeMode.AG
