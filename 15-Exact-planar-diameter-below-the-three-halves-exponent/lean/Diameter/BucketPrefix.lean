module

public import Diameter.Buckets

@[expose] public section

namespace Diameter.Buckets

open Planar.QCircuit Planar.Credit

variable {V : Type} {n h k : Nat} {key : V → Nat}

def sums (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => sums v j + v j

def scan (v : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0,_,s => [s]
  | j+1,i,s => s :: scan v j (i+1) (s+v i)

theorem read_scan (v : Nat → Nat) (n i j : Nat) (le : j ≤ n) :
    (scan v n i (sums v i))[j]? = some (sums v (i+j)) := by
  induction n generalizing i j with
  | zero =>
    have : j = 0 := by omega
    subst j; rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [scan,List.getElem?_cons_succ,←sums,ih (i+1) j (by omega)]
      rw [show i+1+j=i+(j+1) by omega]

def partials (I : Index V n) (key w : V → Nat) (bound : Nat) : Meter (Array Nat) :=
  let t := build I key w bound
  ⟨(scan (fun j => (Meter.read t.out j).out) bound 0 0).toArray,t.work+5*bound+3⟩

def series (t : Array Nat) (j : Nat) := (Meter.read t j).out

theorem partials_spec (I : Index V n) (small : ∀ x, key x < h) (w : V → Nat)
    (cap : h ≤ 2^k) :
    let z := partials I key w h
    (∀ j, j ≤ h → series z.out j = I.mass w (fun x => key x < j)) ∧
    z.work ≤ fee n h k+5*h+3 := by
  obtain ⟨hit,cost⟩ := build_spec I small w cap
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right cost _) _⟩
  let v := fun j => (Meter.read (build I key w h).out j).out
  have all (j : Nat) (le : j ≤ h) : sums v j = I.mass w (fun x => key x < j) := by
    induction j with
    | zero => exact (I.zero w (fun _ b => Nat.not_lt_zero _ b)).symm
    | succ j ih =>
      rw [sums,ih (by omega),show v j = _ from hit _ le,Index.mass,Index.mass,Index.mass,
        ←total_add]
      apply total_congr
      intro x _
      split <;> split <;> split <;> omega
  intro j le
  change ((scan v h 0 0).toArray[j]?).getD 0 = _
  rw [List.getElem?_toArray]
  have b := read_scan v h 0 j le
  rw [Nat.zero_add,sums] at b
  rw [b,Option.getD_some,all j le]

def interval (T : Array Nat) (i j : Nat) := series T (j+1)-series T (i+1)

theorem interval_spec (I : Index V n) {w : V → Nat} {T : Array Nat}
    (pre : ∀ j, j ≤ h → series T j = I.mass w (fun x => key x < j))
    {i j : Nat} (lo : i ≤ j) (hi : j < h) :
    interval T i j = I.mass w (fun x => i < key x ∧ key x ≤ j) := by
  rw [interval,pre _ hi,pre _ (by omega)]
  apply Nat.sub_eq_of_eq_add
  unfold Index.mass
  rw [←total_add]
  apply total_congr
  intro x _
  split <;> split <;> split <;> omega

end Diameter.Buckets
