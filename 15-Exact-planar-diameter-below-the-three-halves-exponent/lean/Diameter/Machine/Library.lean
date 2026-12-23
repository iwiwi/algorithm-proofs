module

public import Diameter.Machine.Tags
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Library conversions and local numberings
-/

namespace Diameter.Machine

universe u z₀

variable {X : Type u} {A : Shape X} {p : Code} {s : Word} {k q : Nat} {d : Bill}
  {xs : List X} {ys zs : Array X}

theorem Paid.popLast (a : Paid A.list (xs.take (xs.length-1)) k p s q d) :
    Paid A.list xs.dropLast k p s q d := by rw [List.dropLast_eq_take] ; exact a

theorem Paid.lastOpt (a : Paid A.option xs[xs.length-1]? k p s q d) :
    Paid A.option xs.getLast? k p s q d := by rw [List.getLast?_eq_getElem?] ; exact a

theorem Paid.concat (a : Paid A.list (ys.toList ++ zs.toList) k p s q d) :
    Paid A.array (ys ++ zs) k p s q d := by
  apply a.retag
  intro v t
  change A.list.atGrade k (ys ++ zs).toList v
  rw [Array.toList_append]
  exact t

theorem Paid.amount {x : X} (a : Paid A x k p s q d) (r : Nat) (h : q ≤ r) :
    Paid A x ((k+1)*(r+1)) p s 0 d := by
  intro active
  obtain ⟨v,w,t⟩ := a active
  have b := Nat.le_mul_of_pos_right (k+1) (Nat.succ_pos r)
  refine ⟨_,w.more ?_,A.up (Nat.le_trans (Nat.le_succ _) b) t⟩
  have l := Nat.mul_le_mul_left (k+1) (Nat.succ_le_succ h)
  simp only [time, allow, Nat.zero_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.le_trans l (Nat.le_succ _)) _

theorem Paid.transport {Z : Sort u} {v w : Z} (T : Z → Type z₀) (B : ∀ z, Shape (T z))
    (e : v = w) {x : T v} (a : Paid (B v) x k p s q d) :
    Paid (B w) (Eq.ndrec (motive:=T) x e) k p s q d := by cases e; exact a

theorem Paid.replace {Z : Sort u} {v w : Z} (T : ∀ z : Z, v = z → Type z₀)
    (B : ∀ z h, Shape (T z h)) (e : v = w) {x : T v rfl} (a : Paid (B v rfl) x k p s q d) :
    Paid (B w e) (Eq.rec (motive:=T) x e) k p s q d := by cases e; exact a

def Shape.numbered {V : Type} {n : Nat} (I : Index V n) : Shape V :=
  Shape.byValue fun x => Word.number (I.key x).val

theorem Paid.thaw {x : X} {l : Nat} (a : Paid (A.frozen l) x k p s q d) :
    Paid A x (k+l) p s q d := by
  intro active
  obtain ⟨v,w,t⟩ := a active
  exact ⟨_,w.more (time.up (Nat.le_add_right ..) (Nat.le_refl _)),A.up (Nat.le_add_left ..) t⟩

end Diameter.Machine

realize_program Trie.left
realize_program Trie.right
realize_program Trie.child
realize_program Trie.value
realize_rec Trie.key by
  intro A i t x U
  by_cases z : x = 0 <;> simp [Safe,reserve,Meter.add,z]
realize_rec Trie.put by
  intro A i t x v U
  unfold Safe
  split
  · simp
  simp only
  split <;> simp [reserve] <;> omega
realize_program Bid.instDecidableLe
realize_program Bid.combine

realize_program Seeded.read
realize_program Direct.arcs
