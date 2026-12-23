module

public import Fast.Transfer

@[expose] public section
namespace Fast
open Mat

variable {F I J D V X K : Type} [Field F]

def rowMap (T : V → Mat F X X) [Fintype X] (x : V × X → F) (t : V × X) :=
  act (T t.1) (fun i => x (t.1,i)) t.2

theorem rowMap_cost [Fintype X] [Fintype V] {c : ℕ} {T : V → Mat F X X}
    (h : ∀ v, Rate (T v) c) : Cost (rowMap T) (Fintype.card (V × X)*c) := by
  rw [Fintype.card_prod,Nat.mul_assoc]
  exact Cost.vary (f:=fun v => act (T v)) h

theorem act_sum [Fintype X] [Fintype K] (T : Mat F X X) (b : K → F)
    (x : K → X → F) (i : X) :
    act T (fun k => ∑ v, b v * x v k) i = ∑ v, b v * act T (x v) i := by
  simp only [act,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun v => Fintype.sum_congr _ _ fun j => by ring

variable [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype V]

/-- A weighted sum over labels and individual queries. For the identity label
matrix each output uses its own input row only. -/
def pencil (S : V → Rot D) (a : Mat F V V) (b : J → F)
    [Fintype I] [DecidableEq I] (x : V × Grid I J D → F) (t : V × Grid I J D) : F :=
  ∑ k : J × V, (b k.1 * a t.1 k.2) *
    act (block F I (S k.2) (S t.1) k.1) (fun i => x (k.2,i)) t.2

variable [Fintype I] [DecidableEq I]

theorem pencil_add (S : V → Rot D) (a c : Mat F V V) (b : J → F)
    (x : V × Grid I J D → F) (t : V × Grid I J D) :
    pencil S (fun w v => a w v + c w v) b x t =
      pencil S a b x t + pencil S c b x t := by
  simp only [pencil,mul_add,add_mul,Finset.sum_add_distrib]

theorem pencil_sum [Fintype K] (S : V → Rot D) (a : K → Mat F V V) (b : J → F)
    (x : V × Grid I J D → F) (t : V × Grid I J D) :
    pencil S (fun w v => ∑ k, a k w v) b x t = ∑ k, pencil S (a k) b x t := by
  simp only [pencil,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

def stage (b : J → F) (x : Grid I J D → F) (t : Grid I J D) : F :=
  ∑ j : J, b j * act (query F I D j) x t

theorem pencil_id [DecidableEq V] (S : V → Rot D) (b : J → F)
    (x : V × Grid I J D → F) (t : V × Grid I J D) :
    pencil S (Mat.idm F V) b x t = stage b (fun i => x (t.1,i)) t.2 := by
  simp [pencil,Fintype.sum_prod_type,idm,mul_ite,ite_mul,block_same,stage]


namespace Aligned
variable {S : V → Rot D} {a : Mat F V V} (g : Aligned S a)

def combine (b : J → F) (x : V × Grid I J D → F) (t : V × Grid I J D) : F :=
  ∑ k : J × V, b k.1 * a t.1 k.2 *
    x (k.2,shuttle (g.rr k.2) (g.rr t.1) k.1 I t.2)

theorem combine_cost (b : J → F) :
    Cost (g.combine (I:=I) b)
      (Fintype.card (V × Grid I J D)*(Fintype.card (J × V)+1)) := by
  exact Cost.reduce (I:=J × V) (J:=V × Grid I J D) (K:=V × Grid I J D) (fun t k => b k.1 * a t.1 k.2)
    (fun t k => (k.2,shuttle (g.rr k.2) (g.rr t.1) k.1 I t.2))

theorem routing (b : J → F) (x : V × Grid I J D → F) (t : V × Grid I J D) :
    rowMap (g.dst I J) (g.combine b (rowMap (g.src I J) x)) t = pencil S a b x t := by
  unfold rowMap combine pencil
  rw [act_sum (g.dst I J t.1) (fun k : J × V => b k.1 * a t.1 k.2)
    (fun k i => act (g.src I J k.2) (fun z => x (k.2,z))
      (shuttle (g.rr k.2) (g.rr t.1) k.1 I i))]
  apply Fintype.sum_congr
  intro k
  by_cases h : a t.1 k.2 = 0
  · simp [h]
  rw [g.entry k.1 h]

theorem cost [Nonempty J] {c : ℕ} (hc : Rate (axisH F I) c) (b : J → F)
    (g : Aligned S a) :
    Cost (pencil (I:=I) S a b) (Fintype.card (V × Grid I J D) *
      (2 * (Fintype.card (Option D)*c) + Fintype.card (J × V)+1)) := by
  have h1 := rowMap_cost (T:=g.src I J) (fun v => port_rate hc _ _)
  have h2 := rowMap_cost (T:=g.dst I J) (fun v => port_rate hc _ _)
  apply (((h1.comp (g.combine_cost b)).comp h2).eq (g.routing b)).more
  exact le_of_eq (by ring)

end Aligned
end Fast
