module

public import RangeMode.AgPeel

@[expose] public section

namespace RangeMode.AG
open Thin Digits Rule Bulk Tensor

def PacketAmp (b : Packet.Base) (F : Nat) :=
  ∀ {C} {x : VectorI}, VecAll x C → ∀ u ≤ b.m, (b.E u x).natAbs ≤ F*C

theorem Amplifies.packet {T : Tile} {s r : Nat} (h : Amplifies T s) (hp : 0<r) :
    PacketAmp (T.base r hp) s := by
  intro C x hx u hu
  change u≤T.M-1 at hu
  exact h (X:=fun a b => x (pair T.D a b)) (fun _ _ => hx _) u (by have := T.hm; omega)

theorem PacketAmp.parity {b : Packet.Base} {s G : Nat} {x : VectorI} (ha : PacketAmp b s)
    (hx : VecAll x G) : VecAll (b.parity.op x) ((b.m+1)*s*G) := by
  intro i
  rw [Nat.mul_assoc]
  apply sum_bound
  intro j hj
  unfold Packet.Base.addend
  split
  · exact ha (x:=fun k => x (pair b.Z k _)) (fun _ => hx _) j (by omega)
  simp

/-- The argument is valid even past the tensor's actual output
length. The final parity coordinate may exceed the radix here. -/
theorem PacketAmp.rows {b : Packet.Base} {s F : Nat} {x : VectorI} (ha : PacketAmp b s)
    (hs : 0<s) (hx : VecAll x F) (cs : List Bool) :
    VecAll (run (b.storage true cs) x) (((b.m+1)*s)^cs.length * F) := by
  induction cs generalizing x with
  | nil => simpa [Packet.Base.storage,run] using hx
  | cons c cs ih =>
    let y (z j : Nat) := run (b.storage true cs) (view x (j*src (b.storage true cs))) z
    have hy (z : Nat) : VecAll (y z) (((b.m+1)*s)^cs.length*F) :=
      fun j => ih (x:=view x (j*src (b.storage true cs))) (fun _ => hx _) z
    intro i
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    cases c
    · exact Nat.le_trans (hy (i%dst (b.storage true cs)) (i/dst (b.storage true cs)))
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hs))
    exact ha.parity (hy (i%dst (b.storage true cs))) (i/dst (b.storage true cs))

theorem PacketAmp.image {b : Packet.Base} {s F k : Nat} {x : VectorI} (ha : PacketAmp b s)
    (hs : 0<s) (hx : VecAll x F) (d w : Nat) {cs : List (List Bool)}
    (h : ∀ u ∈ cs, u.length=k) :
    SmallMem (b.image d w x cs) (cs.length*w) (((b.m+1)*s)^k * F) := by
  induction cs with
  | nil => simp [SmallMem]
  | cons c cs ih =>
    rw [Packet.Base.image,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine append_small ?_ (ih (fun u hu => h u (by simp [hu])))
    intro i _
    rw [Packet.Base.write]
    split
    · rw [Packet.Base.extended]
      split
      · rw [←h c (by simp)]
        exact ha.rows hs hx _ _
      simp
    simp

theorem index_bound {I : Index} {s F : Nat} {X : Matrix} (ha : Amplifies I.t s)
    (hs : 0<s) (hx : Mat X F) (q : Nat) :
    SmallMem (I.build X) (I.space q) ((I.t.M*s)^I.k * F) := by
  apply pack_small
  intro i _
  apply pack_small
  intro j _
  have he : I.L.m+1=I.t.M := Nat.sub_add_cancel I.t.hm
  have hp : PacketAmp I.L s := ha.packet I.hr
  have hv : VecAll (I.stripe X i j) F := fun _ => hx _ _
  rw [Index.unitWords,Packet.Base.space,←Packet.num_masks,←he]
  exact hp.image hs hv _ _ (fun _ h => Packet.mask_len h)

theorem product_bound {P : Product} {X Y : Matrix} (hx : Mat X 1) (hy : Mat Y 1) {C : Nat}
    (ht : P.d*((scale P.m)^P.depth)^2 ≤ C)
    (hs : ((count P.m)^P.h*(scale P.m)^P.h)^P.k ≤ C) :
    SmallMem (P.build X Y) P.body C := by
  apply append_small
  · have ha : Amplifies P.A.t ((scale P.m)^P.h) := by
      rw [P.aTile]; exact Amplifies.grouped (left_scale _) _
    have hw := index_bound (I:=P.A) ha (Nat.pow_pos (scale_pos _)) hx P.r
    rw [P.ak,Nat.mul_one] at hw
    have he : P.A.t.M=(count P.m)^P.h := by rw [P.aTile]; rfl
    rw [he] at hw
    exact fun i hi => Nat.le_trans (hw i hi) hs
  apply append_small
  · have ha : Amplifies P.B.t ((scale P.m)^P.h) := by
      rw [P.bTile]; exact Amplifies.grouped (right_scale _) _
    have hw := index_bound (I:=P.B) ha (Nat.pow_pos (scale_pos _)) hy P.c
    rw [P.bk,Nat.mul_one] at hw
    have he : P.B.t.M=(count P.m)^P.h := by rw [P.bTile]; rfl
    rw [he] at hw
    exact fun i hi => Nat.le_trans (hw i hi) hs
  intro i hi
  have := tree_mag (r:=P.r) (c:=P.c) (z:=P.z) (t:=P.depth) (s:=P.s) hx hy i hi
  rw [Nat.mul_one] at this
  exact Nat.le_trans this ht

end RangeMode.AG
