module

public import RangeMode.AgSimStep

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

namespace Monitor

def stateSize (q : Program) (u : Nat) := 1+extent q+u

def reprWord (q : Program) (s : State) (x : Nat) :=
  if x=0 then s.pc else if x≤extent q then s.reg (x-1) else s.mem (x-(1+extent q))

def snap (q : Program) (s : State) : Mem := fun x => reprWord q s x

def simCost (q : Program) (u k : Nat) :=
  let n := stateSize q u
  n+(k+k*(n+(n+n)))

variable {I : Type} {e : Env I} {q : Program} {h U w l z n k : I → Nat}
  {s : I → State} {m : I → Tape}

theorem Limits.offset (a : Limits e q h U w) : Know e (fun _ => 1+extent q) :=
  Know.lit _ (a.words.le (fun _ => Nat.le_add_right ..))

theorem Limits.size (a : Limits e q h U w) : Know e (fun i => stateSize q (U i)) :=
  a.offset.add a.top a.words

theorem Visible.save (p : Visible e q s) (a : Limits e q h U w) (b : I → Nat) :
    Writes e (fun i => stateSize q (U i)) (fun i => snap q (s i))
      (fun i => stateSize q (U i)) b := by
  apply Writes.constant (r:=fun i => reprWord q (s i)) a.size
  constructor
  intro J g f x hf hx hi
  have ha := a.pull hf
  have hr := p.pull hf
  have ht := ha.lit (extent q) (Nat.le_refl _)
  have hu := hx.sub ha.room.one
  have hv := hr.registers.get (Refines.refl _) (hu.min (ht.sub ha.room.one)) (by
    intro i; have := length_le q; omega)
  have hm := hr.memory.atKey (hx.sub ha.offset)
  apply (hx.eqIf (Know.zero _) hr.pc (hx.leIf ht hv hm)).congr
  intro i
  unfold reprWord; split
  · rfl
  split
  · rw [Nat.min_eq_left (by omega)]; rfl
  rfl

theorem Limits.unpack (a : Limits e q h U w)
    (p : Cached e (fun i => stateSize q (U i)) (fun i => snap q (s i)))
    (hb : ∀ i, (s i).pc<extent q) (hz : ∀ i x, U i≤x → (s i).mem x=0) :
    Visible e q s := by
  refine ⟨?_,⟨?_⟩,?_,hb⟩
  · exact p.nat (Know.zero _) (by intro i; unfold stateSize; omega)
  · intro J g f x hf hx hi
    have ha := a.pull hf
    have hh : ∀ i, 1+x i<stateSize q (U (f i)) := by
      intro i; have := hi i; unfold stateSize; omega
    apply ((p.pull hf).nat (ha.room.one.add hx (ha.words.le (fun i => Nat.le_of_lt (hh i)))) hh).congr
    intro i; have := hi i
    simp [snap,reprWord,show 1+x i≤extent q by omega]
  have ha : Access e U (fun i => (s i).mem) (fun _ => 0) := by
    constructor
    intro J g f x hf hx hi
    have hh : ∀ i, 1+extent q+x i<stateSize q (U (f i)) :=
      fun i => Nat.add_lt_add_left (hi i) _
    have hu := a.pull hf
    apply ((p.pull hf).nat (hu.offset.add hx (hu.words.le (fun i => Nat.le_of_lt (hh i)))) hh).congr
    intro i; simp [snap,reprWord,show ¬1+extent q+x i≤extent q by omega]
  exact ha.padded a.top hz

theorem Visible.simulate (p : Visible e q s) (a : Limits e q h U w)
    (hk : Know e k) (hz : ∀ i x, U i≤x → (s i).mem x=0) :
    Writes e (fun i => stateSize q (U i))
      (fun i => snap q (play q (h i) (U i) (w i) (s i) (k i)))
      (fun i => simCost q (U i) (k i)) (fun i => 2*stateSize q (U i)+1) := by
  let r i j := snap q (play q (h i) (U i) (w i) (s i) j)
  refine (Writes.iterate (r:=r) (τ:=fun i _ => stateSize q (U i)) hk
    (p.save a _) (b:=fun _ => 0) (fun _ => Nat.le_refl _) ?_).mono ?_
  · intro J g f j hf _ _ hc
    have ha := a.pull hf
    have hp := ha.unpack (s:=fun i => play q (h (f i)) (U (f i)) (w (f i))
        (s (f i)) (j i)) hc (by
      intro i
      induction j i with
      | zero => exact p.bound _
      | succ _ ih => exact extent_pc ih)
      (fun i x hx => (tail_play x hx).trans (hz _ _ hx))
    exact (hp.step ha).save ha _
  intro i
  rw [total_const]; exact Nat.le_refl _

end Monitor

end RangeMode.AG
