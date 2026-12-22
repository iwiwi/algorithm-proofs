module

public import RangeMode.AgJudge

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor

def inspect (q : Program) (A : List Nat) (m : Tape) (h t l j : Nat) :=
  if j<l then true else passed q A m h t l (j+1)

def approves (q : Program) (A : List Nat) (m : Tape) (h t : Nat) :=
  every A.length (fun l => every A.length (inspect q A m h t l))

def testCost (q : Program) (h t n : Nat) := steps n (steps n (judgeCost q (h+t) n t))

theorem approves_iff {q : Program} {A : List Nat} {m : Tape} {h t : Nat}
    (hp : Frozen A h m) (ht : 0<t) :
    approves q A m h t ↔ ReadyIndex q A h m t := by
  simp only [approves,every_iff,inspect,passed]
  constructor
  · intro ha
    refine ⟨hp,?_⟩
    intro l z hl hz
    cases z with
    | zero => omega
    | succ j =>
      have hh := ha l (by omega) j hz
      rw [ite_eq_right (by omega)] at hh
      exact (result_iff ht hl hz).mp hh
  intro ha l _ j hj
  split
  · trivial
  exact (result_iff ht (by omega) hj).mpr (ha.2 _ _ (by omega) hj)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {A : I → List Nat}
  {q : Program} {d h t l j : I → Nat} {m : I → Tape}

structure Bench (e : Env I) (q : Program) (A : I → List Nat) (m : I → Tape)
    (h t d : I → Nat) : Prop where
  read : Judge (e.showing d) q A m h t
  area : Zone e d d (fun i => d i+1) (fun i => simSpace q (h i+t i))
  zero : ∀ i, e.m i (d i)=0

theorem Bench.pull (p : Bench e q A m h t d) (hf : Refines e g f) :
    Bench g q (fun i => A (f i)) (fun i => m (f i)) (fun i => h (f i))
      (fun i => t (f i)) (fun i => d (f i)) := by
  have hm := hf.visible p.area.visible
  refine ⟨p.read.pull hm,⟨p.area.room.pull hf,p.area.header.pull hm,p.area.dest.pull hm,
    ?_,fun _ => Nat.le_refl _,fun _ => Nat.lt_succ_self _,?_,?_⟩,?_⟩
  · intro i; rw [hf.same]; exact p.area.low _
  · intro i; exact Nat.lt_of_lt_of_le (p.area.fit _) (hf.seen i)
  · intro i k hk
    exact (hf.mem i _ (Nat.lt_trans (Nat.add_lt_add_left hk _) (p.area.fit _))).trans
      (p.area.blank _ _ hk)
  intro i; exact (hf.mem i _ (p.area.limit _)).trans (p.zero _)

theorem Bench.item (p : Bench e q A m h t d)
    (hl : Know e l) (hj : Know e j) (hs : ∀ i, j i<(A i).length) :
    Test e (fun i => inspect q (A i) (m i) (h i) (t i) (l i) (j i))
      (fun i => judgeCost q (h i+t i) (A i).length (t i)) := by
  apply Eval.casesLE hl hj
  · let P := fun i => l i≤j i
    let a := p.pull (e.on_refines (Subtype.val (p:=P)))
    have hz := (hj.cut P).add a.area.room.one
      ((a.read.length.pull a.area.fixed).le (fun _ => hs _))
    apply ((hl.cut P).eval _).thenEval
    apply ((hz.next _).eval _).thenEval
    let b := a.read
    let r := b.pull ((e.cut P).showing (fun i => d i.val) |>.next_refines (fun i => l i.val))
    let z := fun i : Subtype P => j i.val+1
    let s := r.pull (Env.next_refines _ z)
    have ha := (a.area.next (fun i => l i.val)).next z
    have hb := Judge.run (e:=((e.cut P).next (fun i => l i.val)).next z) (d:=fun i => d i.val)
      s ha a.zero ((Know.bound ((e.cut P).showing (fun i => d i.val)) (fun i => l i.val)).next z)
      (Know.bound (((e.cut P).showing (fun i => d i.val)).next (fun i => l i.val)) z) (fun i => hs _) (fun i => Nat.le_succ_of_le i.property)
    apply Test.congr hb
    intro i; simp only [inspect,ite_eq_right (Nat.not_lt.mpr i.property),id_eq,z]
  apply ((p.area.room.one.cut _).eval _).congr
  intro i; change 1=Probe.bit (inspect q (A i.val) (m i.val) (h i.val) (t i.val) (l i.val) (j i.val))
  rw [inspect,ite_eq_left i.property]; rfl

theorem Bench.verify (p : Bench e q A m h t d) :
    Test e (fun i => approves q (A i) (m i) (h i) (t i))
      (fun i => testCost q (h i) (t i) (A i).length) := by
  have hn := p.read.array.1.pull p.area.fixed
  apply Test.every p.area.room hn
  intro J g f l hf hl _
  apply Test.every (p.area.room.pull hf) (hn.pull hf)
  intro K a u j hu hj hi
  exact (p.pull (hf.trans hu)).item (hl.pull hu) hj hi

end Monitor

end RangeMode.AG
