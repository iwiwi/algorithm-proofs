module

public import Diameter.PortForest

@[expose] public section

/-!
# Using the same interval updates on two consecutive copies of a row
-/

namespace Diameter.Probe

open Rope

variable {b k W : Nat} {xs : List Edit} {x : Rope} {B : Book}

def doubled (b : Nat) (f : Fin b → Int) (i : Nat) : Int :=
  if h : i < b then f ⟨i,h⟩ else if h : i < 2*b then f ⟨i-b,by omega⟩ else 0

def jump (b : Nat) (e : Edit) : Edit := ⟨b+e.lo,b+e.hi,e.delta⟩

def duplicate (b : Nat) (xs : List Edit) := xs ++ xs.map (jump b)

theorem duplicate_length (b : Nat) (xs : List Edit) : (duplicate b xs).length = 2*xs.length := by
  simp [duplicate];omega

theorem duplicate_fits (p : Fits b W xs) : Fits (2*b) W (duplicate b xs) := by
  intro e h
  rcases List.mem_append.mp h with m|m
  · exact ⟨Nat.le_trans (p _ m).1 (by omega),(p _ m).2⟩
  obtain ⟨d,m0,rfl⟩ := List.mem_map.mp m
  exact ⟨by have := (p _ m0).1;unfold jump;dsimp only;omega,(p _ m0).2⟩

theorem jump_inc (b : Nat) (e : Edit) (i : Nat) : (jump b e).inc i =
    if i < b then 0 else e.inc (i-b) := by
  change (if b+e.lo ≤ i ∧ i < b+e.hi then e.delta else (0:Int)) =
    if i < b then 0 else (if e.lo ≤ i-b ∧ i-b < e.hi then e.delta else 0)
  by_cases h : i < b
  · rw [ite_eq_right (show ¬(b+e.lo ≤ i ∧ i < b+e.hi) by omega),ite_eq_left h]
  rw [ite_eq_right h]
  by_cases h : b+e.lo ≤ i ∧ i < b+e.hi
  · rw [ite_eq_left h,ite_eq_left (by omega)]
  rw [ite_eq_right h,ite_eq_right (by omega)]

theorem duplicate_amount (p : Fits b W xs) (i : Nat) :
    amount (duplicate b xs) i = doubled b (fun j => amount xs j.val) i := by
  induction xs with
  | nil => simp [duplicate,amount_nil,doubled]
  | cons x xs ih =>
    have lim := (p x (.head _)).1
    have e := ih (fun y m => p y (.tail _ m))
    rw [duplicate,amount_append] at e ⊢
    rw [List.map_cons,amount_cons,amount_cons,jump_inc]
    unfold doubled at *
    by_cases h : i < b
    · rw [dite_eq_left h] at e ⊢
      dsimp only at e ⊢
      rw [ite_eq_left h,amount_cons];omega
    rw [dite_eq_right h] at e ⊢
    rw [ite_eq_right h,show x.inc i = 0 from ite_eq_right (by omega)]
    split at e
    next l =>
      rw [dite_eq_left l]
      dsimp only at e ⊢;rw [amount_cons];omega
    next u =>
      rw [dite_eq_right u,show x.inc (i-b) = 0 from ite_eq_right (by omega)]
      omega

theorem partialAbs (p : Fits b W xs) (j i : Nat) :
    (change xs j i).natAbs ≤ W*xs.length := by
  induction xs generalizing j with
  | nil => simp [change]
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [change_succ,List.length_cons,Nat.mul_succ]
      have lim : (x.inc i).natAbs ≤ W := by
        rw [Edit.inc]; split
        · exact (p x (.head _)).2
        simp
      have m := ih (fun y m => p y (.tail _ m)) j
      omega

def applyEdits (k : Nat) (B : Book) (x : Rope) (xs : List Edit) : Meter (Book × Rope) :=
  let z := history k B x xs
  ⟨(z.out.1,z.out.2[xs.length]?.getD x),z.work+3*xs.length+2⟩

def rate (cap M k : Nat) := rowFee cap M k+3

theorem applied {cap M : Nat} (snd : B.Sound) (good : Ok B k x)
    (small : ∀ i, i < 2^k → (x.val 0 k i).natAbs ≤ W)
    (size : B.size+(1+4*k)*xs.length ≤ cap)
    (magnitude : W+W*xs.length ≤ M) (fits : Fits b W xs) :
    let z := applyEdits k B x xs
    Version B k z.out ∧ z.out.1.size ≤ B.size+(1+4*k)*xs.length ∧
    (∀ i, i < 2^k → z.out.2.val 0 k i = x.val 0 k i + amount xs i) ∧
    z.work ≤ 3+rate cap M k*xs.length := by
  have p := history_spec snd good xs
  obtain ⟨y,eq,a,e⟩ := p.version xs.length (Nat.le_refl _)
  have w := history_work snd good size (m:=M) (by
    intro j _ i b
    have := small i b
    have := partialAbs fits j i
    omega)
  simp only [applyEdits,eq,Option.getD_some,rate,Nat.add_mul (rowFee ..) 3]
  exact ⟨⟨p.sound,p.retains,a⟩,p.count,fun i b => by simpa [change,amount] using e i b,by omega⟩

end Diameter.Probe
