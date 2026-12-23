module

public import Diameter.Scatter
public import Diameter.StringHistory

@[expose] public section

namespace Diameter.Cuts.Placement

open Fan

variable {b l k : Nat}

def before (p : Placement b l) (h : 0 < b) (t : Nat) (j : Nat) : Meter Bool :=
  ⟨decide ((p.put (point h j)).val < t),3⟩

def cut (p : Placement b l) (h : 0 < b) (t : Nat) := bisect (p.before h t) 0 b

theorem cut_spec (p : Placement b l) (h : 0 < b) (t : Nat) (cap : b < 2^k) :
    let z := p.cut h t
    z.work ≤ 1+4*k ∧ z.out ≤ b ∧ ∀ j : Fin b, j.val < z.out ↔ (p.put j).val < t := by
  let f := fun i => (p.before h t i).out
  let r := lastPass f b
  have le : r ≤ b := lastPass_le f b
  have atPos (j : Fin b) : f j.val = true ↔ (p.put j).val < t := by
    have eq : point h j.val = j := Fin.ext (point_ok _ _ j.isLt)
    simp only [f,before,eq,decide_eq_true_eq]
  have iff (i : Nat) (hi : i < b) : f i = true ↔ i < r := by
    refine ⟨fun y => lastPass_greatest (p:=f) hi y,?_⟩
    intro lt
    have ll := le
    generalize e : r = a at lt ll
    cases a with
    | zero => omega
    | succ j =>
      have hj : j < b := by omega
      have good := (atPos ⟨j,hj⟩).mp (lastPass_pass (p:=f) (k:=b) (j:=j) e)
      exact (atPos ⟨i,hi⟩).mpr (Nat.lt_of_le_of_lt (p.mono (Nat.le_of_lt_succ lt)) good)
  have claim := bisect_spec (p:=p.before h t) (fee:=3) cap (Nat.zero_le r)
    (by omega) (fun i _ u => ⟨iff i (by omega),Nat.le_refl _⟩)
  exact ⟨claim.2,claim.1.symm ▸ le,fun j =>
    (show j.val < (p.cut h t).out ↔ j.val < r by rw [cut,claim.1]).trans
      ((iff _ j.isLt).symm.trans (atPos j))⟩

end Diameter.Cuts.Placement

namespace Diameter.Probe

open Planar.QCircuit TimeLine Rope Cuts

variable {D : Type} {b l k : Nat} {p : Placement b l}

def compact (p : Placement b l) (h : 0 < b) (s : Span D) : Meter Edit :=
  let a := p.cut h s.start
  let z := p.cut h s.stop
  ⟨⟨a.out,z.out,1⟩,a.work+z.work+2⟩

def steps (p : Placement b l) (h : 0 < b) (W : Nat) (xs : List (Span D)) :
    Meter (List Edit) :=
  let t := Meter.batch xs (compact p h)
  ⟨⟨0,b,-(W : Int)⟩::t.out,t.work+2⟩

def amount (xs : List Edit) (i : Nat) := (xs.map (fun e => e.inc i)).sum

theorem compact_spec (h : 0 < b) (s : Span D) (cap : b < 2^k) :
    let z := compact p h s
    z.work ≤ 4+8*k ∧ z.out.hi ≤ b ∧
    ∀ i : Fin b, z.out.inc i.val =
      if s.start ≤ (p.put i).val ∧ (p.put i).val < s.stop then 1 else 0 := by
  obtain ⟨a,_,l⟩ := p.cut_spec h s.start cap
  obtain ⟨z,t,r⟩ := p.cut_spec h s.stop cap
  refine ⟨by dsimp only [compact];omega,t,?_⟩
  intro i
  dsimp only [compact,Edit.inc]
  have := l i
  have := r i
  split <;> split <;> omega

theorem amount_nil (i : Nat) : amount [] i = 0 := rfl

theorem amount_cons (e : Edit) (xs : List Edit) (i : Nat) :
    amount (e::xs) i = e.inc i+amount xs i := by simp [amount]

theorem amount_append (xs ys : List Edit) (i : Nat) :
    amount (xs++ys) i = amount xs i + amount ys i := by simp [amount]

theorem steps_length (h : 0 < b) (W : Nat) (xs : List (Span D)) :
    (steps p h W xs).out.length = xs.length+1 := by simp [steps,Meter.batch]

theorem steps_work (h : 0 < b) (W : Nat) (xs : List (Span D)) (cap : b < 2^k) :
    (steps p h W xs).work ≤ 1+(2+(4+8*k))*xs.length+2 :=
  Nat.add_le_add_right (Meter.batch_cost (fun x _ => (compact_spec (p:=p) h x cap).1)) _

theorem steps_values [DecidableEq D] (h : 0 < b) (W : Nat)
    (xs : List (Span D)) (d : D) (i : Fin b) :
    amount (steps p h W (xs.filter fun e => decide (e.data = d))).out i.val =
      value xs (p.put i).val d - W := by
  let g := fun x => (compact p h (D:=D) x).out
  let f := fun x : Span D => decide (x.data = d)
  have exact : amount ((xs.filter f).map g) i.val = value xs (p.put i).val d := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have z := (compact_spec (p:=p) h x (depth_lt b)).2.2 i
      rw [List.filter_cons]
      unfold value howMany at *
      rw [now_cons]
      by_cases e : x.data = d
      · simp only [f,e,decide_true,↓reduceIte,List.map_cons,amount_cons,g,z]
        unfold g f at ih
        split <;> simp [ih]
      unfold f at ih
      simp only [f,e,decide_false,Bool.false_eq_true,↓reduceIte,ih]
      split <;> simp [e]
  change amount (⟨0,b,-(W : Int)⟩::(xs.filter f).map g) i.val = _
  rw [amount_cons,exact,Edit.inc,ite_eq_left ⟨Nat.zero_le _,i.isLt⟩]
  dsimp only
  omega

end Diameter.Probe
