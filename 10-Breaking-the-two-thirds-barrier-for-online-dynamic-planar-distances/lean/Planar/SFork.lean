module
public import Planar.SPick

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
universe u
variable {I : Type u} {G : Ctx I} {X : I → Cell} {P : I → Bool} {t : I → Nat}

theorem forkFast (h : G.Test P) (l r : {i // P i = true} → I)
    (moves : (G.on (fun i => P i = true)).Fast
      (fun j => pair (G.env (l j)) (G.env (r j))))
    (finish : (G.on (fun i => P i = false)).Fast (fun j => X j))
    (join : ((G.on (fun i => P i = true)).extend
        (fun j => pair (X (l j)) (X (r j)))).Fast (fun j => X j))
    (same : ∀ j, G.size (l j) = G.size j ∧ G.size (r j) = G.size j)
    (pay : ∀ j : {i // P i = true}, 1+t (l j)+t (r j) ≤ t j)
    (pos : ∀ i, 1 ≤ t i) : G.Paid X t := by
  let d : I → Kids I := fun i => if p : P i = true then .two (l ⟨i,p⟩) (r ⟨i,p⟩) else .zero
  apply recursion (Y:=G.env) (s:=fun _ => 0) d
  · apply sides h
    · let H := G.on (fun i => P i = true)
      apply Fast.same (H.here.pair (moves.left.pair (moves.right.pair H.null)))
      intro j
      simp [H,on,use,packet,d,Kids.load,j.property,head,tail]
    · let H := G.on (fun i => P i = false)
      apply Fast.same (H.here.pair H.null)
      intro j
      simp [H,on,use,packet,d,Kids.load,j.property]
  · let H := G.shift (packet G.env d X)
    have flag : H.Test P := H.here.left.next h
    apply sides flag
    · let K := H.on (fun i => P i = true)
      refine Fast.next (Fast.same (K.here.left.pair
        (K.here.right.left.pair K.here.right.right.left))
        (Y:=fun j : {i // P i = true} => pair (G.env j.val) (pair (X (l j)) (X (r j)))) ?_) join
      intro j
      simp [K,on,use,H,shift,packet,d,Kids.load,j.property,head,tail]
    · let K := H.on (fun i => P i = false)
      exact K.here.left.next finish
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p,Kids.work,Nat.add_assoc,Nat.zero_add] using pay ⟨i,p⟩
    · simpa only [d,dite_eq_right p,Kids.work,Nat.add_zero] using pos i
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p] using same ⟨i,p⟩
    · simp [d,p]

namespace Divide

structure Slot (h b : I → Nat) where
  i : I
  k : Nat
  a : Nat
  z : Nat
  fuel : k ≤ h i
  low : a ≤ z
  high : z ≤ b i

variable {h b : I → Nat}

def input (s : Slot h b) := pair (nat s.k) (pair (nat s.a) (nat s.z))
def ctx (G : Ctx I) (h b : I → Nat) := (G.use (Slot.i (h:=h) (b:=b))).extend input
def mid (s : Slot h b) := (s.a+s.z)/2
def more (s : Slot h b) := decide (0 < s.k) && decide (s.a+1 < s.z)
def work (s : Slot h b) := max 1 (2*(s.z-s.a)-1)
abbrev Live (h b : I → Nat) := {s : Slot h b // more s = true}

def left (s : Slot h b) : Slot h b :=
  ⟨s.i,s.k-1,s.a,mid s,Nat.le_trans (Nat.sub_le ..) s.fuel,
    by have := s.low;unfold mid;omega,
    by have := s.low;have := s.high;unfold mid;omega⟩
def right (s : Slot h b) : Slot h b :=
  ⟨s.i,s.k-1,mid s,s.z,Nat.le_trans (Nat.sub_le ..) s.fuel,
    by have := s.low;unfold mid;omega,s.high⟩
def start (h b : I → Nat) (i : I) : Slot h b :=
  ⟨i,h i,0,b i,Nat.le_refl _,Nat.zero_le _,Nat.le_refl _⟩

theorem access (G : Ctx I) (h b : I → Nat) :
    Access G (ctx G h b) Slot.i := extend_access ..

structure Read (G : Ctx I) (h b : I → Nat) : Prop where
  k : (ctx G h b).Idx Slot.k
  a : (ctx G h b).Idx Slot.a
  z : (ctx G h b).Idx Slot.z

theorem read (k : G.Count h) (n : G.Count b) : Read G h b :=
  let j := access G h b
  let x := (ctx G h b).here.right
  ⟨⟨x.left,(k.pull j).mono Slot.fuel⟩,
    ⟨x.right.left,(n.pull j).mono (fun s => Nat.le_trans s.low s.high)⟩,
    ⟨x.right.right,(n.pull j).mono Slot.high⟩⟩

theorem Read.more (r : Read G h b) : (ctx G h b).Test Divide.more :=
  ((Idx.const _ 0).lt r.k).and (r.a.increment.lt r.z)
theorem Read.mid (r : Read G h b) : (ctx G h b).Idx Divide.mid :=
  (r.a.add r.z).div (Idx.const _ 2)
theorem Read.left (r : Read G h b) :
    (ctx G h b).Fast (fun s => (ctx G h b).env (Divide.left s)) :=
  (ctx G h b).here.left.pair ((r.k.sub (Idx.const _ 1)).1.pair (r.a.1.pair r.mid.1))
theorem Read.right (r : Read G h b) :
    (ctx G h b).Fast (fun s => (ctx G h b).env (Divide.right s)) :=
  (ctx G h b).here.left.pair ((r.k.sub (Idx.const _ 1)).1.pair (r.mid.1.pair r.z.1))

theorem pay (s : Live h b) : 1 + work (left s.val) + work (right s.val) ≤ work s.val := by
  have := s.property
  simp [more] at this
  simp only [work,left,right,mid]
  omega

theorem beginHere (k : G.Idx h) (n : G.Idx b) : Access (ctx G h b) G (start h b) :=
  ⟨fun _ => rfl,(k.1.pair ((Idx.const G 0).1.pair n.1)).add⟩

end Divide

end Planar.SCPU.Ctx
