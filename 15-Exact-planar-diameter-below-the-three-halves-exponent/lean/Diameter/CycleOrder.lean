module

public import Diameter.Excursions

@[expose] public section

/-!
# Bidirectional index of one orbit

We follow the permutation once from the chosen root, building a
contiguous vertex array and scattering the corresponding ranks.
-/

namespace Diameter.CycleOrder

open Planar.QCircuit Planar.QFace Planar.Target Cycles

variable {D E : Type} {n k : Nat} {f : D → D}

def path (f : D → D) : Nat → D → List D
  | 0, _ => []
  | m+1, d => d :: path f m (f d)

theorem path_eq (f : D → D) (m : Nat) (d : D) :
    path f m d = List.ofFn (fun i : Fin m => visit f d i.val) := by
  induction m generalizing d with
  | zero => simp [path]
  | succ m ih =>
    rw [path,ih,List.ofFn_succ]
    refine congrArg (List.cons d) (congrArg List.ofFn ?_)
    funext i
    change visit f (visit f d 1) i.val = visit f d (i.val+1)
    rw [←plus,Nat.add_comm]

def Cyclic (f : D → D) := ∀ x y, Along f x y

def Ordered (f : D → D) (d : D) (I : Index D n) :=
  ∀ x, code I x = offset f d x

variable [DecidableEq D]

def build (I : Index D n) (d : D) (ok : Cyclic f) (cap : n ≤ 2^k) : Meter (Index D n) :=
  let a := (path f n d).toArray
  let t := scan (code I) f d n d 0 .empty
  let b := Slots.store I (fun x => t.out.key (code I x))
  let key := Slots.atKey I b.out
  have o : Orbits f (fun _ => ()) :=
    ⟨fun _ => ⟨d,rfl⟩,fun x y => ⟨fun _ => ok x y,fun _ => rfl⟩⟩
  have pos (x : D) : key x = offset f d x := by
    unfold key b
    rw [Slots.load]
    simpa only [ite_true] using (scan_one I o (codes I cap) d () rfl .empty).1 x
  let kx (x : D) : Fin n := ⟨key x,by rw [pos]; exact offset_small I (ok d x)⟩
  let val (i : Fin n) := a[i.val]?.getD d
  have left (x : D) : val (kx x) = x := by
    simp [val,kx,a,path_eq,pos,(offset_ok (ok d x)).1]
  have right (i : Fin n) : kx (val i) = i := by
    have one : ∀ x y, I.val (kx x) = I.val (kx y) → x = y := by
      intro x y h
      have e := congrArg I.key h
      rw [I.right,I.right] at e
      rw [←left x,e,left]
    obtain ⟨x,h⟩ := onto_of_one I _ one (I.val i)
    have e := congrArg I.key h
    rw [I.right,I.right] at e
    rw [←e,left]
  ⟨⟨kx,val,left,right⟩,5*n+4+t.work+b.work⟩

def fee (n k : Nat) := 5*n+4+n*(k+4)+(2+(k+1+4)*n)

theorem build_spec (I : Index D n) (d : D) (ok : Cyclic f) (cap : n ≤ 2^k) :
    let z := build I d ok cap
    Ordered f d z.out ∧ z.work ≤ fee n k := by
  have o : Orbits f (fun _ => ()) :=
    ⟨fun _ => ⟨d,rfl⟩,fun x y => ⟨fun _ => ok x y,fun _ => rfl⟩⟩
  let t := scan (code I) f d n d 0 .empty
  have z := scan_one I o (codes I cap) d () rfl .empty
  constructor
  · intro x
    change Slots.atKey I (Slots.store I (fun y => t.out.key (code I y))).out x = _
    rw [Slots.load]
    simpa only [ite_true] using z.1 x
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.le_trans z.2 (Nat.mul_le_mul_right _ (I.bound _))) _)
    (Slots.cost I (fun x => t.out.key_cost ((codes I cap).size x)))

omit [DecidableEq D] in
theorem Ordered.at_index {d : D} {I : Index D n} (p : Ordered f d I) (i : Fin n) :
    offset f d (I.val i) = i.val := by rw [←p,Cycles.code,I.right]

omit [DecidableEq D] in
theorem mapped (g : E → E) (lift : D → E) (one : ∀ x y, lift x = lift y → x = y)
    (step : ∀ x, lift (f x) = g (lift x)) (ok : Cyclic f) (d x : D) :
    offset g (lift d) (lift x) = offset f d x := by
  have e (i) : lift (visit f d i) = visit g (lift d) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [visit,step,ih,visit]
  have p := offset_ok (ok d x)
  have atX : visit g (lift d) (offset f d x) = lift x := by rw [←e,p.1]
  have q := offset_ok (atX ▸ follows g (lift d) (offset f d x) :
    Along g (lift d) (lift x))
  exact Nat.le_antisymm (q.2 _ atX) (p.2 _ (one _ _ ((e _).trans q.1)))

end Diameter.CycleOrder
