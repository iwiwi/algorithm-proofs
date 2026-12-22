module
public import Planar.SMatrix

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
variable {I : Type} {G : Ctx I} {X : I → Cell} {P : I → Bool} {s t : I → Nat}

theorem conditional (h : G.Paid (fun i => bit (P i)) s)
    (a : (G.on (fun i => P i = true)).Paid (fun i => X i) (fun i => s i))
    (b : (G.on (fun i => P i = false)).Paid (fun i => X i) (fun i => s i)) :
    G.Paid X s := by
  apply h.bind
  let H := G.extend (fun i => bit (P i))
  have p : H.Test P := H.here.right
  apply branch p
  · let K := H.on (fun i => P i = true)
    exact K.here.left.thenPay a
  · let K := H.on (fun i => P i = false)
    exact K.here.left.thenPay b

theorem fork (h : G.Paid (fun i => bit (P i)) s) (l r : {i // P i = true} → I)
    (moves : (G.on (fun i => P i = true)).Paid
      (fun j => pair (G.env (l j)) (G.env (r j))) (fun j => s j))
    (finish : (G.on (fun i => P i = false)).Paid (fun j => X j) (fun j => s j))
    (join : ((G.on (fun i => P i = true)).extend
        (fun j => pair (X (l j)) (X (r j)))).Paid (fun j => X j) (fun j => s j))
    (same : ∀ j, G.size (l j) = G.size j ∧ G.size (r j) = G.size j)
    (pay : ∀ j : {i // P i = true}, s j+1+t (l j)+t (r j) ≤ t j)
    (pos : ∀ i, s i+1 ≤ t i) : G.Paid X t := by
  let d : I → Kids I := fun i => if p : P i = true then .two (l ⟨i,p⟩) (r ⟨i,p⟩) else .zero
  apply recursion (Y:=G.env) (s:=s) d
  · apply conditional h
    · let H := G.on (fun i => P i = true)
      apply Paid.same ((H.here.paid _).pair (moves.left.pair (moves.right.pair (H.null.paid _))))
      intro j
      simp [H,on,use,packet,d,Kids.load,j.property,head,tail]
    · let H := G.on (fun i => P i = false)
      apply Paid.same ((H.here.pair H.null).paid _)
      intro j
      simp [H,on,use,packet,d,Kids.load,j.property]
  · let H := G.shift (packet G.env d X)
    have flag : H.Paid (fun i => bit (P i)) s := H.here.left.thenPay h
    apply conditional flag
    · let K := H.on (fun i => P i = true)
      refine Fast.thenPay (Fast.same (K.here.left.pair
        (K.here.right.left.pair K.here.right.right.left))
        (Y:=fun j : {i // P i = true} => pair (G.env j.val) (pair (X (l j)) (X (r j)))) ?_) join
      intro j
      simp [K,on,use,H,shift,packet,d,Kids.load,j.property,head,tail]
    · let K := H.on (fun i => P i = false)
      exact K.here.left.thenPay finish
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p,Kids.work,Nat.add_assoc] using pay ⟨i,p⟩
    · simpa only [d,dite_eq_right p,Kids.work,Nat.add_zero] using pos i
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p] using same ⟨i,p⟩
    · simp [d,p]

theorem Bound.product {v : I → Nat} (u : G.Small v)
    (l : ∀ i, s i ≤ v i*(t i+1)) : G.Bound s t := by
  obtain ⟨e,h⟩ := u
  exact ⟨e,fun i => Nat.le_trans (l i) (Nat.mul_le_mul_right _ (h i))⟩
theorem Paid.product {v : I → Nat} (x : G.Paid X s) (u : G.Small v)
    (l : ∀ i, s i ≤ v i*(t i+1)) : G.Paid X t := x.weaken (Bound.product u l)

theorem Idx.twoPow (a : G.Idx s) (u : G.Small s) : G.Idx (fun i => 2^s i) := by
  have q : G.Count (fun i => 2^s i) := by
    apply Small.le (u.add (Small.const G 2))
    intro i
    change bits (((2^s i:Nat)):Int) ≤ _
    simp [bits,Nat.log2_two_pow]
  let f := fun (_ : I) (j : Nat) => nat (2^j)
  refine ⟨Paid.quick (linear a f (Idx.const G 1).1 ?_) u,q⟩
  let H := withPrev G s f
  have b : H.Idx (fun j => 2^j.j) :=
    ⟨withPrev_cell ..,(q.pull (withPrev_access G s f)).mono
      (fun j => Nat.pow_le_pow_right (by decide) (Nat.le_of_lt j.below))⟩
  exact ((b.mul (Idx.const H 2)).same (y:=fun j => 2^(j.j+1))
    (by intro j;rw [Nat.pow_succ])).1

end Planar.SCPU.Ctx
