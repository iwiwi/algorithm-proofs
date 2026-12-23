module

public import Diameter.CompareRun

@[expose] public section

/-!
# Distributing arbitrary records to indexed bins

A record is shared through its list cell. Scanning the resulting
lists at distinct addresses charges each original record at most once.
-/

namespace Diameter.Scatter

open Planar.QCircuit Planar.Credit Cycles

variable {X Y Z : Type} {n k : Nat} {I : Index X n} {key : Y → X} {xs : List Y}

def fold (g : Y → Nat) : List Y → Meter (Trie (List Y))
  | [] => ⟨.empty,1⟩
  | y::ys =>
    let t := fold g ys
    let a := t.out.key (g y)
    (t.out.put (g y) (y::a.out)).add (t.work+a.work+4)

theorem folded (g : Y → Nat) (xs : List Y) (j : Nat) :
    ((fold g xs).out.key j).out = xs.filter (fun y => decide (g y = j)) := by
  induction xs with
  | nil => rw [fold,Trie.key_empty];rfl
  | cons x xs ih =>
    rw [fold,Meter.add_out,Trie.key_put,List.filter_cons]
    by_cases u : g x = j
    · simp [u,ih]
    simp [Ne.symm u,u,ih]

theorem fold_cost {g : Y → Nat} (small : ∀ y, g y < 2^k) (xs : List Y) :
    (fold g xs).work ≤ 1+xs.length*(2*k+6) := by
  induction xs with
  | nil => simp [fold]
  | cons x xs ih =>
    let t := (fold g xs).out
    have := t.key_cost (small x)
    have := t.put_cost (x::(t.key (g x)).out) (small x)
    rw [fold,Meter.add_work,List.length_cons,Nat.succ_mul xs.length]
    unfold t at *
    omega

def build (I : Index X n) (key : Y → X) (xs : List Y) : Meter (X → List Y) :=
  let t := fold (code I ∘ key) xs
  let a := Slots.store I fun x => t.out.key (code I x)
  ⟨Slots.atKey I a.out,t.work+a.work+3⟩

def fee (n k l : Nat) := 1+l*(2*k+6)+(2+(k+1+4)*n)+3

theorem cost (cap : n ≤ 2^k) (I : Index X n) (key : Y → X) (xs : List Y) :
    (build I key xs).work ≤ fee n k xs.length :=
  Nat.add_le_add_right (Nat.add_le_add
    (fold_cost (g:=code I ∘ key) (fun y => (codes I cap).size (key y)) _)
    (Slots.cost _ (fun x => Trie.key_cost _ ((codes I cap).size x)))) _

theorem atKey [DecidableEq X] (I : Index X n) (key : Y → X) (xs : List Y) (x : X) :
    (build I key xs).out x = xs.filter (fun y => decide (key y = x)) := by
  unfold build
  dsimp only
  rw [Slots.load,folded]
  apply List.filter_congr
  intro y _
  simp only [Function.comp_apply,decide_eq_decide]
  exact ⟨fun h => I.inj (Fin.ext h),congrArg (code I)⟩

theorem mem {x : X} {y : Y} :
    y ∈ (build I key xs).out x ↔ y ∈ xs ∧ key y = x := by
  letI := Enumeration.equal I
  simp [atKey]

theorem reads (I : Index X n) (key : Y → X) (xs : List Y) {zs : List Z}
    (get : Z → X) (one : (zs.map get).Nodup) :
    total (fun z => ((build I key xs).out (get z)).length) zs ≤ xs.length := by
  classical
  rw [←total_map zs get (fun x => ((build I key xs).out x).length)]
  induction xs with
  | nil => simp [atKey,total_const]
  | cons x xs ih =>
    have u := total_pick (zs.map get) one (fun _ => 1)
      (P:=fun z => key x = z) (h:=1)
      (fun _ _ e f => e.symm.trans f) (fun _ _ => Nat.le_refl _)
    have eq (z : X) :
        ((build I key (x::xs)).out z).length =
        (if key x = z then 1 else 0) + ((build I key xs).out z).length := by
      rw [atKey,atKey,List.filter_cons];by_cases e : key x = z <;> simp [e,Nat.add_comm]
    simp only [eq,total_add,List.length_cons]
    omega

theorem unique (I : Index X n) (key : Y → X) (xs : List Y) {zs : List X} (nd : zs.Nodup) :
    total (fun x => ((build I key xs).out x).length) zs ≤ xs.length :=
  reads I key xs id (by simpa)

end Diameter.Scatter
