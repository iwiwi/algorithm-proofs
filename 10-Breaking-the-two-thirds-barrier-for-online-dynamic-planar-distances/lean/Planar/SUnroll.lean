module
public import Planar.SRec

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
universe u
variable {I : Type u} {G : Ctx I} {X : I → Cell} {s t : I → Nat} {P : I → Bool}

theorem unroll (h : G.Test P) (next : {i // P i = true} → I)
    (move : (G.on (fun i => P i = true)).Paid (fun j => G.env (next j)) (fun j => s j))
    (finish : (G.on (fun i => P i = false)).Paid (fun j => X j) (fun j => s j))
    (join : ((G.on (fun i => P i = true)).extend (fun j => X (next j))).Paid
      (fun j => X j) (fun j => s j))
    (same : ∀ j, G.size (next j) = G.size j)
    (pay : ∀ j : {i // P i = true}, s j+1+t (next j) ≤ t j)
    (base : ∀ i, P i = false → s i+1 ≤ t i) :
    G.Paid X t := by
  let d : I → Kids I := fun i => if p : P i = true then .one (next ⟨i,p⟩) else .zero
  apply recursion (Y:=G.env) (s:=s) d
  · apply branch h
    · let H := G.on (fun i => P i = true)
      apply Paid.same ((H.here.paid _).pair (move.pair (H.null.paid _)))
      intro j
      simp [H,on,use,packet,d,Kids.load,j.property]
    · let H := G.on (fun i => P i = false)
      apply Paid.same ((H.here.paid _).pair (H.null.paid _))
      intro j
      simp [H,on,use,packet,d,Kids.load,j.property]
  · let H := G.shift (packet G.env d X)
    have flag : H.Test P := H.here.left.next h
    apply branch flag
    · let K := H.on (fun i => P i = true)
      refine Fast.thenPay (Fast.same (K.here.left.pair K.here.right.left)
        (Y:=fun j : {i // P i = true} => .pair (G.env j.val) (X (next j))) ?_) join
      intro j
      simp [K,on,use,H,shift,packet,d,Kids.load,j.property]
    · let K := H.on (fun i => P i = false)
      exact K.here.left.thenPay finish
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p,Kids.work] using pay ⟨i,p⟩
    · simpa only [d,dite_eq_right p,Kids.work,Nat.add_zero] using base i (by simpa using p)
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p] using same ⟨i,p⟩
    · simp [d,p]

theorem unrollFast (h : G.Test P) (next : {i // P i = true} → I)
    (move : (G.on (fun i => P i = true)).Fast (fun j => G.env (next j)))
    (finish : (G.on (fun i => P i = false)).Fast (fun j => X j))
    (join : ((G.on (fun i => P i = true)).extend (fun j => X (next j))).Fast
      (fun j => X j))
    (same : ∀ j, G.size (next j) = G.size j)
    (pay : ∀ j, t (next j) < t j) : G.Paid X t := by
  have bound : G.Bound (fun i => t i + 1) t := ⟨0,by simp [scale]⟩
  apply Paid.weaken _ bound
  exact unroll (s:=fun _ => 0) h next move finish join same
    (by intro j;have k := pay j;dsimp;omega) (fun _ _ => Nat.succ_pos _)

theorem Paid.quick (p : G.Paid X t) (s : G.Small t) : G.Fast X := by
  obtain ⟨e,h⟩ := s
  exact p.weaken ⟨e,fun i => by simpa using h i⟩

theorem Idx.ext (a : G.Idx t) (x : I → Cell) : (G.extend x).Idx t := ⟨a.1.ext x,a.2⟩
theorem Test.ext (a : G.Test P) (x : I → Cell) : (G.extend x).Test P := Fast.ext a x

end Planar.SCPU.Ctx
