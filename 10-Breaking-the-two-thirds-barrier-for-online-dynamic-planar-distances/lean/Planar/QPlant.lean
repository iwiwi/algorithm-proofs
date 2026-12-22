module
public import Planar.QHeap

@[expose] public section

namespace Planar.QMinimum.Tree

def plant (d : Score) (m : Nat) (p : Nat → Bool) : Nat → Nat → Nat → Tree
  | 0,a,b => if a < b then flag a (p a) else .void
  | h+1,a,b =>
    if a+1 < b then combine d m (plant d m p h a ((a+b)/2)) (plant d m p h ((a+b)/2) b)
    else if a < b then flag a (p a) else .void

def seedCost (d : Score) (m : Nat) (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,_,_ => 1
  | h+1,a,b =>
    if a+1 < b then
      let c := (a+b)/2
      seedCost d m p h a c + seedCost d m p h c b +
      (fuseCost d m (plant d m p h a c) (plant d m p h c b) + 1)
    else 1

variable {d : Score} {n m a b h : Nat} {p : Nat → Bool} {t : Tree}

def Planted (d : Score) (m : Nat) (p : Nat → Bool) (a b : Nat) (t : Tree) :=
  Built d m t a b ∧ (∀ i, t.rows i ↔ a ≤ i ∧ i < b ∧ p i = true)

theorem seed (short : b ≤ a+1) : Planted d m p a b (if a < b then flag a (p a) else .void) := by
  split
  · have : b = a+1 := by omega
    subst b
    cases u : p a with
    | true =>
      refine ⟨.tip _,fun i => ?_⟩
      change i = a ↔ _
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _,Nat.lt_succ_self _,u⟩
      · exact fun ⟨_,_,_⟩ => by omega
    | false =>
      refine ⟨.void _ _,fun i => iff_of_false id ?_⟩
      rintro ⟨lo,hi,w⟩
      have : i = a := by omega
      subst i;rw [u] at w;contradiction
  · exact ⟨.void _ _,fun i => iff_of_false id (fun ⟨_,_,_⟩ => by omega)⟩

theorem planted (M : Monge d n m) (big : b ≤ n) (size : b-a ≤ 2^h) (p : Nat → Bool) :
    Planted d m p a b (plant d m p h a b) := by
  induction h generalizing a b with
  | zero => exact seed (by rw [Nat.pow_zero] at size;omega)
  | succ h ih =>
    rw [plant]
    split
    · rename_i long
      rw [Nat.pow_succ] at size
      have x := ih (a:=a) (b:=(a+b)/2) (by omega) (by omega)
      have y := ih (a:=(a+b)/2) (b:=b) big (by omega)
      refine ⟨x.1.fuse y.1 long big M,fun i => ?_⟩
      rw [combine,rows,union,x.2,y.2]
      grind
    · exact seed (by omega)

theorem grow (M : Monge d n m) (big : b ≤ n) (size : b-a ≤ 2^h) (p : Nat → Bool) :
    seedCost d m p h a b + (joinRate m h+1) ≤ max (b-a) 1 * (joinRate m h+2) := by
  have single {a b : Nat} (h : Nat) :
      1+(joinRate m h + 1) ≤ max (b-a) 1 * (joinRate m h+2) := by
    have := Nat.mul_le_mul_right (joinRate m h+2) (Nat.le_max_right (b-a) 1)
    rw [Nat.one_mul] at this
    omega
  induction h generalizing a b with
  | zero => exact single _
  | succ h ih =>
    rw [seedCost]
    split
    · rename_i long
      dsimp only
      have small := size;rw [Nat.pow_succ] at small
      have x := (planted M (a:=a) (b:=(a+b)/2) (h:=h) (by omega) (by omega) p).1
      have y := (planted M (a:=(a+b)/2) (h:=h) big (by omega) p).1
      have z := fuse_bound x y big M size
      have r := ih (a:=a) (b:=(a+b)/2) (by omega) (by omega)
      have s := ih (a:=(a+b)/2) (b:=b) big (by omega)
      have sum := Nat.add_le_add r s
      rw [←Nat.add_mul,show max ((a+b)/2-a) 1 + max (b-(a+b)/2) 1 = max (b-a) 1 by omega] at sum
      have le := rate_mono m h
      have w := Nat.mul_le_mul_right (joinRate m (h+1)-joinRate m h)
          (Nat.le_max_right (b-a) 1)
      rw [Nat.one_mul] at w
      have E := congrArg (fun k => max (b-a) 1 * k) (Nat.add_sub_of_le le)
      rw [Nat.mul_add] at E
      rw [Nat.mul_add] at sum ⊢
      omega
    · exact single _

end Planar.QMinimum.Tree
