module

public import Diameter.CycleSolver

@[expose] public section

/-!
# Lists of retained records

Filtering an enumeration produces both a compact array and a reverse
index. The reverse lookup table is fully materialized before further use.
-/

namespace Diameter

open Planar.QCircuit Planar.Credit Cycles

structure Enumeration (X : Type) where
  n : Nat
  ix : Index X n

namespace Enumeration

variable {X Y : Type} {n m k : Nat} {P : X → Prop}

def equal (I : Index X n) : DecidableEq X := fun x y =>
  if e : I.key x = I.key y then isTrue (I.inj e)
  else isFalse (fun h => e (congrArg I.key h))

def filtered (I : Index X n) (test : X → Bool) (ok : ∀ x, test x ↔ P x)
    (cap : n ≤ 2^k) : Meter (Enumeration {x // P x}) :=
  let xs := I.list.filter test
  let t := Positions.build (code I) 0 xs
  let a := Slots.store I (Positions.find (code I) t.out)
  let rank x := (Slots.atKey I a.out x).getD 0
  let arr := xs.toArray
  have hit : ∀ x, x ∈ xs ↔ P x := by
    intro x
    simp [xs,I.all,ok]
  have keys := Positions.built (codes I cap) (I.unique.filter test)
  have get (x) (h : P x) : xs[rank x]? = some x := by
    obtain ⟨j,p⟩ := keys.exists.mpr ((hit x).mpr h)
    change (Positions.find (code I) t.out x).out = some j at p
    have e : rank x = j := by unfold rank a; rw [Slots.load,p]; rfl
    rw [e]
    exact (keys x j).mp p
  let key (x : {x // P x}) : Fin arr.size :=
    ⟨rank x.val,by
      obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp (get _ x.property)
      simpa only [arr,List.size_toArray] using b⟩
  let val (i : Fin arr.size) : {x // P x} :=
    ⟨arr[i],by apply (hit _).mp; simp [arr,List.getElem_mem]⟩
  have left (x : {x // P x}) : val (key x) = x := by
    apply Subtype.ext
    obtain ⟨b,e⟩ := List.getElem?_eq_some_iff.mp (get _ x.property)
    simpa [val,key,arr] using e
  have right (i : Fin arr.size) : key (val i) = i := by
    have hi := i.isLt
    simp only [arr,List.size_toArray] at hi
    have eq : xs[i.val]? = some (val i).val := by
      rw [List.getElem?_eq_getElem hi]; simp [val,arr]
    have e : (Positions.find (code I) t.out (val i).val).out = some i.val :=
      (keys _ _).mpr eq
    apply Fin.ext
    change rank _ = _
    unfold rank a
    rw [Slots.load,e]
    rfl
  ⟨⟨arr.size,⟨key,val,left,right⟩⟩,6*n+6+t.work+a.work⟩

theorem filtered_size (I : Index X n) (test : X → Bool) (ok : ∀ x, test x ↔ P x)
    (cap : n ≤ 2^k) :
    (filtered I test ok cap).out.n = I.count P :=
  (filtered I test ok cap).out.ix.equal (I.subtype P)

def fee (n k : Nat) := 9+n*(k+3)+(k+11)*n

theorem filtered_cost (I : Index X n) (test : X → Bool) (ok : ∀ x, test x ↔ P x)
    (cap : n ≤ 2^k) :
    (filtered I test ok cap).work ≤ fee n k := by
  let xs := I.list.filter test
  let t := Positions.build (code I) 0 xs
  have c : t.work ≤ 1+n*(k+3) := by
    apply Nat.le_trans (Positions.build_cost (codes I cap) _ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
      simpa only [I.length] using List.length_filter_le test I.list)) _
  have p := Slots.cost I (Positions.find_cost (codes I cap) t.out)
  change 6*n+6+t.work+(Slots.store I (Positions.find (code I) t.out)).work ≤ _
  simp only [fee,Nat.add_mul] at p ⊢
  omega

def inverse [Inhabited X] (I : Index X n) (f : X → X) : Meter (X → X) :=
  let t := first (code I) f I.list
  let tab := Slots.store I (fun x => t.out.key (code I x))
  ⟨Slots.atKey I tab.out,n+2+t.work+tab.work⟩

theorem inverse_spec [Inhabited X] (I : Index X n) {a : X → Y} {f : X → X}
    (o : Orbits f a) (cap : n ≤ 2^k) :
    Inverse f (inverse I f).out ∧ (inverse I f).work ≤ fee n k := by
  constructor
  · apply Inverse.of_right I
    intro x
    obtain ⟨y,rfl⟩ := o.onto x
    unfold inverse
    dsimp only
    rw [Slots.load]
    exact first_spec (codes I cap) y (I.all y)
  have u := first_cost (codes I cap) f I.list
  rw [I.length] at u
  have t := Slots.cost I (fun x => (first (code I) f I.list).out.key_cost ((codes I cap).size x))
  simp only [inverse,fee,Nat.add_mul,Nat.mul_add] at u t ⊢
  omega

end Enumeration
end Diameter
