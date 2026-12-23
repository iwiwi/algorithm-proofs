module

public import Diameter.Many.Labels

@[expose] public section

/-!
# The nested searches

Each recursion that sends a question to the inner search removes
one layer. A continuation at the same layer reduces the current
interval height. The fuel counts depth only. The separate work
account charges *both* recursive calls.
-/

namespace Diameter.Many

open Planar.QCircuit Hub

abbrev Layer := Array Int × Array Int
abbrev Service := Tags → Meter (Array Int)

variable {X : Type} {n L i C : Nat}

def cap (I : Index X n) (w : Layer) (Z : X → X → Int) (x y : X) :=
  min (Z x y) (Slots.atKey I w.1 x + Slots.atKey I w.2 y)

def lower (I : Index X n) (Z : X → X → Int) : List Layer → X → X → Int
  | [] => Z
  | w::ws => cap I w (lower I Z ws)

def height (L : Nat) := depth (2*L)

def zeros (I : Index X n) := fill I (fun _ => 0)

def drive (I : Index X n) (L : Nat) (get : Service) :
    Nat → List Layer → Tags → Nat → Array Nat → Meter (Array Int)
  | 0, _, _, _, _ => ⟨#[],1⟩
  | _+1, [], t, _, _ => (get t).add 2
  | g+1, w::ws, t, 0, k =>
    let u := narrow I L t (Slots.atKey I w.2) 0 (Slots.atKey I k)
    let s := zeros I
    let m := drive I L get g ws u.out (height L) s.out
    let a := bottom I k L (Slots.atKey I w.1) (Slots.atKey I m.out)
    ⟨a.out,u.work+s.work+m.work+a.work+17⟩
  | g+1, w::ws, t, i+1, k =>
    let u := narrow I L t (Slots.atKey I w.2) i (fun x => right (Slots.atKey I k x))
    let s := zeros I
    let m := drive I L get g ws u.out (height L) s.out
    let j := step I k L i (Slots.atKey I w.1) (Slots.atKey I m.out)
    let a := drive I L get g (w::ws) t i j.out
    let v := keep I k L i (Slots.atKey I w.1) (Slots.atKey I m.out) a.out
    ⟨v.out,u.work+s.work+m.work+j.work+a.work+v.work+29⟩

def solve (I : Index X n) (L : Nat) (get : Service) (ws : List Layer) : Meter (Array Int) :=
  let s := zeros I
  let a := drive I L get (1+(height L+1)*ws.length) ws (s.out,s.out) (height L) s.out
  ⟨a.out,s.work+a.work+6⟩

def fuel (L i : Nat) : List Layer → Nat
  | [] => 1
  | _::ws => 1+(height L+1)*ws.length+(i+1)

def shift (n L : Nat) := fee n (bits n L)+20*n+50

def span (n L C r : Nat) := (C+2+shift n L)*(height L+2)^r

def charge (n L C i : Nat) : List Layer → Nat
  | [] => C+2
  | _::ws => span n L C ws.length*(i+1)

theorem full_fuel (L : Nat) (ws : List Layer) :
    fuel L (height L) ws = 1+(height L+1)*ws.length := by
  cases ws <;> simp [fuel,Nat.mul_succ,Nat.add_assoc]

theorem span_pos (n L C r : Nat) : shift n L ≤ span n L C r :=
  Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem call_cost (n L C : Nat) (ws : List Layer) :
    charge n L C (height L) ws + shift n L ≤ span n L C ws.length := by
  cases ws with
  | nil => simp [charge,span]
  | cons w ws =>
    have h := span_pos n L C ws.length
    have e : span n L C (w::ws).length = span n L C ws.length*(height L+1)+span n L C ws.length := by
      rw [←Nat.mul_succ,List.length_cons,span,Nat.pow_succ,←Nat.mul_assoc]
      rfl
    rw [charge,e]
    exact Nat.add_le_add_left h _

def Valid (I : Index X n) (L : Nat) (ws : List Layer) :=
  ∀ w ∈ ws, (∀ x, (Slots.atKey I w.1 x).natAbs ≤ L) ∧
    (∀ x, (Slots.atKey I w.2 x).natAbs ≤ L)

def Good (I : Index X n) (L : Nat) (Z : X → X → Int)
    (t : Tags) (i : Nat) (k : Array Nat) (v : Array Int) : List Layer → Prop
  | [] => Answers I t L Z v
  | w::ws => ∀ x, Hub.Best L (masked I t L (lower I Z ws))
      (Slots.atKey I w.1) (Slots.atKey I w.2) x i (Slots.atKey I k x) (Slots.atKey I v x)

variable {I : Index X n} {t : Tags} {Z : X → X → Int} {v : Array Int} {ws : List Layer}

theorem full {L : Nat} (u : Valid I L ws)
    (g : Good I L Z t (height L) (zeros I).out v ws) : Answers I t L (lower I Z ws) v := by
  cases ws with
  | nil => exact g
  | cons w ws =>
    intro x a h
    refine (g x a h).trans (exists_congr fun y => ?_)
    have q := (u w (List.mem_cons_self ..)).2 y
    have p : bucket L (Slots.atKey I w.2) (height L) y = Slots.atKey I (zeros I).out x := by
      simp only [zeros,fill,Slots.load,bucket,height]
      apply Nat.div_eq_of_lt
      have := depth_lt (2*L)
      omega
    rw [p,masked_ge h,lower,cap,Int.le_min]
    exact ⟨fun s => ⟨s.2.1.1,s.2.1.2,s.2.2⟩,fun s => ⟨rfl,⟨s.1,s.2.1⟩,s.2.2⟩⟩

end Diameter.Many
