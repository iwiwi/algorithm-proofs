module

public import Diameter.Components
public import Diameter.Rotation.QPiece

@[expose] public section

namespace Diameter

open Planar.QCircuit Planar.Credit Cycles

namespace Slots

variable {V X : Type} {n k : Nat}

def store (I : Index V n) (g : V → Meter X) :=
  (Meter.array I.list g).add (n+1)

def atKey [Inhabited X] (I : Index V n) (t : Array X) (x : V) : X :=
  (Meter.read t (code I x)).out

@[simp] theorem load [Inhabited X] (I : Index V n) (g : V → Meter X) (x : V) :
    atKey I (store I g).out x = (g x).out := by
  simp [atKey,store,Meter.read,Meter.array,code,Index.list,I.left]

theorem cost (I : Index V n) {g : V → Meter X} (small : ∀ x, (g x).work ≤ k) :
    (store I g).work ≤ 2+(k+4)*n := by
  have := Meter.array_work (f:=g) (xs:=I.list) (fun x _ => small x)
  rw [I.length] at this
  rw [store,Meter.add_work,Nat.add_mul]
  rw [Nat.add_mul] at this
  omega

def pick (I : Index V n) (p : V → Bool) (v : V) : Meter V :=
  ⟨(I.list.find? p).getD v,4*n+2⟩

theorem picked (I : Index V n) (p : V → Bool) (v : V) (some : ∃ x, p x) :
    p (pick I p v).out := by
  obtain ⟨x,hx⟩ := some
  unfold pick
  cases eq : I.list.find? p
  · exact ((List.find?_eq_none.mp eq) _ (I.all x) hx).elim
  exact List.find?_some eq

end Slots

namespace Buckets

variable {V : Type} {n k bound : Nat} {key : V → Nat}

def fold (key w : V → Nat) : List V → Meter (Trie Nat)
  | [] => ⟨.empty,1⟩
  | x::xs =>
    let t := fold key w xs
    let b := t.out.key (key x)
    (t.out.put (key x) (w x+b.out)).add (t.work+b.work+4)

theorem fold_spec (key w : V → Nat) (xs : List V) (j : Nat) :
    ((fold key w xs).out.key j).out =
      total (fun x => if key x = j then w x else 0) xs := by
  induction xs with
  | nil =>
    rw [fold,Trie.key_empty]; rfl
  | cons x xs ih =>
    rw [fold,Meter.add_out,Trie.key_put,total]
    by_cases u : key x = j
    · simp [u,ih]
    simp [Ne.symm u,u,ih]

theorem fold_cost (small : ∀ v, key v < 2^k) (w : V → Nat) (xs : List V) :
    (fold key w xs).work ≤ 1+xs.length*(2*k+6) := by
  induction xs with
  | nil => simp [fold]
  | cons x xs ih =>
    let t := (fold key w xs).out
    have := t.key_cost (small x)
    have := t.put_cost (w x+(t.key (key x)).out) (small x)
    rw [fold,Meter.add_work,List.length_cons,Nat.succ_mul xs.length]
    unfold t at *
    omega

def build (I : Index V n) (key w : V → Nat) (bound : Nat) :=
  let t := fold key w I.list
  (Meter.tabulate bound t.out.key).add (n+t.work+1)

def fee (n b k : Nat) := 4+n*(2*k+7)+(k+4)*b

theorem build_spec (I : Index V n) (small : ∀ v, key v < bound) (w : V → Nat)
    (cap : bound ≤ 2^k) :
    let t := build I key w bound
    (∀ j, j < bound → (Meter.read t.out j).out = I.mass w (fun x => key x = j)) ∧
    t.work ≤ fee n bound k := by
  have work := fold_cost (fun x => Nat.lt_of_lt_of_le (small x) cap) w I.list
  have mat := Meter.tabulate_work (n:=bound) (g:=(fold key w I.list).out.key)
    (d:=k+1) (fun i hi => Trie.key_cost _ (Nat.lt_of_lt_of_le hi cap))
  rw [I.length] at work
  constructor
  · intro j hj
    rw [build,Meter.add_out,Meter.tabulate_read hj,fold_spec]
    unfold Index.mass
    apply total_congr
    intro x _
    split <;> rfl
  rw [build,Meter.add_work,fee,Nat.mul_add n]
  rw [Nat.mul_add n] at work
  rw [Nat.add_assoc k,show 1+3=4 from rfl] at mat
  omega

end Buckets
end Diameter
