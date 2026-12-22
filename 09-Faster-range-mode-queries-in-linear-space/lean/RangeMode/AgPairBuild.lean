module

public import RangeMode.AgPhaseBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Digits
open Sweep (Pool)

def edgeWork (a : Band.Params) (k : Nat) := a.d*a.Z^k

theorem edge_pos (a : Band.Params) (k : Nat) : 0<edgeWork a k :=
  Nat.mul_pos a.dp (Nat.pow_pos a.zp)

theorem edge_d (a : Band.Params) (k : Nat) : a.d≤edgeWork a k :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos a.zp)

theorem edge_Z (a : Band.Params) (k : Nat) : a.Z^k≤edgeWork a k :=
  Nat.le_mul_of_pos_left _ a.dp

theorem edge_mono (a : Band.Params) {i j : Nat} (h : i≤j) :
    edgeWork a i≤edgeWork a j := Nat.mul_le_mul_left _ (a.power h)

theorem edge_step (a : Band.Params) {j k n t : Nat} (hn : n≤a.Z^j)
    (ht : t≤edgeWork a k) : steps n t≤edgeWork a (j+(k+1)) :=
  scaledSteps a hn ht a.dp

theorem edge_bill (a : Band.Params) (k : Nat) : pairCount a*edgeWork a k=graphBill a k :=
  (Nat.mul_assoc _ _ _).symm

def pairImage (a : Band.Params) (v : Nat → Tape) := pack a.G (fun x y => (v x y : Int))

variable {I : Type} {e : Env I} {a : I → Band.Params} {v : I → Nat → Tape} {s : I → Nat}

theorem Scalars.pairCount (h : Scalars e a) : Know e (fun i => AG.pairCount (a i)) :=
  h.G.mul h.G (h.square (fun _ => pair_NN _))

theorem Scalars.printPairs (h : Scalars e a) (k : Nat)
    (run : ∀ {J : Type} {g : Env J} {f : J → I} {x y : J → Nat}, Refines e g f →
      Know g x → (∀ i, x i<(a (f i)).G) → Know g y → (∀ i, y i<(a (f i)).G) →
      Eval g (fun i => v (f i) (x i) (y i)) (fun i => edgeWork (a (f i)) k)) :
    Writes e (fun i => AG.pairCount (a i)) (fun i => pairImage (a i) (v i))
      (fun i => graphBill (a i) k) s := by
  refine (Writes.batch (t:=fun i => edgeWork (a i) k) h.pairCount ?_).atTime 2 ?_
  · intro J g f j hf hj hi
    have hg := h.G.pull hf
    exact Signed.ofNat (run hf (hj.div hg) (fun i =>
      (Nat.div_lt_iff_lt_mul (a _).gp).mpr (hi i)) (hj.mod hg) (fun _ => Nat.mod_lt _ (a _).gp))
  intro i; rw [steps,Nat.mul_add,edge_bill,Nat.mul_one]
  have := pair_bill (a i) k; omega

end RangeMode.AG
