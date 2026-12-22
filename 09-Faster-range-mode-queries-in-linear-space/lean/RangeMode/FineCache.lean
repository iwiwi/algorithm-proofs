module

public import RangeMode.FinePayload

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

open Thin Ladder Probe Packed Deep Dense

/-- A single callback delivers the candidate and its comparison score. -/
structure Entry where
  key : Nat
  value : Nat

def update (d : Nat) (old fresh : Entry) : Entry :=
  if d=0 ∨ old.value < fresh.value then fresh else old

/-- Sequential callback semantics. Each transition visits one index once.
The previous winner is part of the state, never read from a callback. -/
inductive Scan (f : Nat → Work Entry) : Nat → Entry → Nat → Prop
  | start : Scan f 0 ⟨0,0⟩ 0
  | step {d e t} (prev : Scan f d e t) {r : Work Entry} (fetch : f d=r) :
      Scan f (d+1) (update d e r.val) (t+r.time)

def selected (f : Nat → Work Entry) (n : Nat) :=
  (f (Directory.champion (fun i => (f i).val.value) n)).val

theorem scan_eq (f : Nat → Work Entry) (n : Nat) (hn : 0<n) :
    Scan f n (selected f n) (total n fun i => (f i).time) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      have he : selected f 1=(f 0).val := by simp [selected,Directory.champion]
      rw [he]
      exact Scan.step Scan.start (r:=f 0) rfl
    have hv : selected f (n+1) = update n (selected f n) (f n).val := by
      unfold selected update
      rw [Directory.champion]
      simp only [hz,false_or]
      split <;> rfl
    rw [hv,total]
    exact Scan.step (ih (by omega)) rfl

def groupItem (a : Ref.Core) (P : Prefixes) (x : Dense.Fields) (m : Mem)
    (i j c d : Nat) : Work Entry :=
  let v := Dense.probe a P x m i j c d
  ⟨⟨d,if 0 < v.val.toNat then d+1 else 0⟩,v.time+128⟩

def rankItem (a : Ref.Core) (P : Prefixes) (x : Dense.Fields)
    (i j c g r : Nat) : Work Entry :=
  let k := x.key (Dense.col a c) (a.b.anchor j) (Digits.pair a.b.E g r)
  ⟨⟨k,score P i j k⟩,1024⟩

/-- The dense subroutine admits two successive single-pass scans at
exactly the assigned charge. This theorem counts callback invocations.
It does not implement their internals as machine instructions. -/
theorem cached (a : Ref.Core) (P : Prefixes) (x : Dense.Fields) (m : Mem) (i j c : Nat) :
    let v := Dense.candidate a P x m i j c
    ∃ g h t u, Scan (groupItem a P x m i j c) a.b.groups g t ∧
      Scan (rankItem a P x i j c g.key) a.b.E h u ∧
      v.val=h.key ∧ v.time=256+t+u := by
  intro v
  let f := groupItem a P x m i j c
  let g := selected f a.b.groups
  let e := rankItem a P x i j c g.key
  refine ⟨g,_,_,_,scan_eq f _ (Dense.gp a),scan_eq e _ a.b.he,rfl,?_⟩
  change _ = 256+_+total a.b.E (fun _ => 1024)
  rw [total_const,Nat.mul_comm a.b.E]
  rfl

end RangeMode.Fine
