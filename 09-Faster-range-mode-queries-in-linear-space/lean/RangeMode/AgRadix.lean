module

public import RangeMode.AgWriteFilter

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe
open Concrete (Order distribute initial_order part)

def digitsOrder (A : List Nat) : Nat → List Nat
  | 0 => List.range A.length
  | d+1 => distribute A d (digitsOrder A d)

theorem digits_order (A : List Nat) (d : Nat) : Order A d (digitsOrder A d) := by
  induction d with
  | zero => exact initial_order A
  | succ d ih => exact ih.next

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {A x : I → List Nat} {n d z : I → Nat} {b : I → Bool}

theorem Flag.neg (hb : Flag e b) (he : Room e) : Flag e (fun i => !(b i)) := by
  apply Know.congr (he.one.sub hb)
  intro i; dsimp only; cases (b i) <;> rfl

theorem Cached.sameLength (h : Cached e n (fun i => listCells (x i)))
    (hl : ∀ i, (x i).length=n i) : RandomList e x := by
  rw [←show (fun i => (x i).length)=n from funext hl] at h
  exact h.list

/-- Read a length-indexed list of keys. -/
def RandomKeys (e : Env I) (A : I → List Nat) :=
  Access e (fun i => (A i).length) (fun i => Positions.key (A i)) (fun _ => 0)

theorem RandomKeys.pull (h : RandomKeys e A) (hf : Refines e g f) :
    RandomKeys g (fun i => A (f i)) :=
  ⟨fun hg hj hi => h.get (hf.trans hg) hj hi⟩

theorem RandomKeys.distribute (hk : RandomKeys e A) (hr : Room e)
    (hd : Know e d) (ha : RandomList e (fun i => digitsOrder (A i) (d i))) :
    Produces e (fun i => digitsOrder (A i) (d i+1)) (fun i => 2*(A i).length) z := by
  have ht (side : Bool) : Produces e
      (fun i => (digitsOrder (A i) (d i)).filter (part (A i) (d i) side))
      (fun i => (digitsOrder (A i) (d i)).length) z := by
    apply ha.filter
    intro J g f j hf hj hi
    have hg := hr.pull hf
    have hx : Know g (fun i => Positions.key (A (f i)) (j i)) :=
      hk.get hf hj (fun i => (digits_order _ _).bound (hi i))
    have hl := Flag.le hg ((hx.shr (hd.pull hf)).mod hg.two) (Know.zero _)
    cases side
    · exact hl.neg hg
    exact hl
  apply ((ht true).append (ht false)).mono
  intro i; rw [(digits_order _ _).len]; omega

def digitSteps (n d : Nat) := n+(d+d*(2*n+(n+n)))

theorem sort_digits (hk : RandomKeys e A) (hr : Room e)
    (hn : Know e (fun i => (A i).length)) (hd : Know e d)
    (hs : ∀ i, 2*(A i).length+1≤z i) :
    Produces e (fun i => digitsOrder (A i) (d i))
      (fun i => digitSteps (A i).length (d i)) z := by
  let r := fun i j => listCells (digitsOrder (A i) j)
  have hb : Writes e (fun i => (A i).length) (fun i => r i 0)
      (fun i => (A i).length) z := by
    simpa only [Produces,List.length_range] using!
      ((RandomList.naturals hn).produce (s:=z))
  have hp := Writes.iterate (r:=r) (τ:=fun i _ => 2*(A i).length)
    (b:=fun _ => 0) hd hb hs
  suffices hh : Writes e (fun i => (A i).length) (fun i => r i (d i))
      (fun i => digitSteps (A i).length (d i)) z from
    hh.resize (fun i => (digits_order _ _).len.symm)
  simp only [total_const] at hp
  apply hp
  intro J g f j hf hj _ h
  have ht := h.sameLength (x:=fun i => digitsOrder (A (f i)) (j i))
    (fun _ => (digits_order _ _).len)
  exact Writes.resize ((hk.pull hf).distribute (z:=fun _ => 0) (hr.pull hf) hj ht)
    (fun _ => (digits_order _ _).len)

end RangeMode.AG
