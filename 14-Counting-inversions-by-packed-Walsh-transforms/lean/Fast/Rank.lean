module

public import Fast.Pencil

@[expose] public section
namespace Fast
open Mat

variable {F V W X J I D : Type} [Field F]

theorem lowRank {Q : Mat F X X} [Fintype V] [DecidableEq V] [Fintype W]
    [Fintype X] [DecidableEq X] {c : ℕ} (h : Rate Q c)
    (L : Mat F W V) (R : Mat F V W) :
    Mat.Costs ((L ⊚ R) ⊠ Q)
      (Fintype.card X * (Fintype.card W * (Fintype.card V+1) +
        Fintype.card W*c + Fintype.card V * (Fintype.card W+1))) := by
  classical
  have hL : Mat.Costs L (Fintype.card V * (Fintype.card W+1)) := Cost.linear L id
  have hR : Mat.Costs R (Fintype.card W * (Fintype.card V+1)) := Cost.linear R id
  have hI : Mat.Costs (idm F X) 0 := by simpa [Rate] using Rate.idm F X
  have hW : Mat.Costs (idm F W) 0 := by simpa [Rate] using Rate.idm F W
  have hc := Mat.Costs.mul (hR.kron hI) (Mat.Costs.kron hW h)
  have hh := hc.mul (hL.kron hI)
  rw [mul_kron,mul_kron,id_mul,mul_id,id_mul] at hh
  exact hh.more (le_of_eq (by ring))

def fiberPerm (e : V → Equiv.Perm X) : Equiv.Perm (V × X) where
  toFun t := (t.1,e t.1 t.2)
  invFun t := (t.1,(e t.1).symm t.2)
  left_inv t := by simp
  right_inv t := by simp

variable [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype V]

def moved (I : Type) [Fintype I] [DecidableEq I] (S : V → Rot D) (a : Mat F V V) (j : J) :=
  let e := fiberPerm fun v => applyLocal j ((S v).lift I)
  re (a ⊠ query F I D j) e e

theorem moved_act (S : V → Rot D) (a : Mat F V V) (j : J)
    (x : V × Grid I J D → F) (t : V × Grid I J D) :
    act (moved I S a j) x t = ∑ v, a t.1 v *
      act (block F I (S v) (S t.1) j) (fun i => x (v,i)) t.2 := by
  simp only [act,Fintype.sum_prod_type,moved,re,fiberPerm,Equiv.coe_fn_mk,kron,
    Finset.mul_sum,block_re,mul_assoc]

theorem moved_cost [Fintype W] [DecidableEq V] {c : ℕ} (h : Rate (axisH F I) c)
    (S : V → Rot D) (L : Mat F W V) (R : Mat F V W) (j : J) :
    Mat.Costs (moved I S (L ⊚ R) j)
      (Fintype.card (Grid I J D) * (Fintype.card W * (Fintype.card V+1) +
      Fintype.card W*(Fintype.card (Option D)*c) + Fintype.card V * (Fintype.card W+1))) :=
  (lowRank (rate_along j (Rate.power h)) L R).re _ _

def rkcost (v w m p c : ℕ) := m * (w*(v+1) + w*(p*c) + v*(w+1) + v) + v*(m+1)

theorem rank_pencil [Fintype W] [DecidableEq V] {c : ℕ} (h : Rate (axisH F I) c)
    (S : V → Rot D) (L : Mat F W V) (R : Mat F V W) (b : J → F) :
    Cost (pencil (I:=I) S (L ⊚ R) b)
      (Fintype.card (Grid I J D) * rkcost (Fintype.card V) (Fintype.card W)
        (Fintype.card J) (Fintype.card (Option D)) c) := by
  have hh := Cost.sum
    (f:=fun j x t => b j * act (moved I S (L ⊚ R) j) x t)
    (fun j => Cost.scalar (moved_cost h S L R j) (fun _ => b j))
  apply Cost.more (Cost.eq hh ?_) ?_
  rotate_left
  · simp only [Grid,Fintype.card_prod,rkcost]
    exact le_of_eq (by ring)
  · intro x t
    simp only [moved_act,pencil,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

/-- Factorization on the labels, allowing scalar arithmetic in the field
of the data and address changes over the binary field. -/
structure Routing (F V W C D : Type) [Field F] [Fintype D] [DecidableEq D]
    [Fintype W] [Fintype C] [DecidableEq V] where
  s : V → Rot D
  left : Mat F W V
  right : Mat F V W
  free : C → Mat F V V
  compatible : ∀ k, Aligned s (free k)
  identity : ∀ i j, (left ⊚ right) i j + ∑ k, free k i j = Mat.idm F V i j

def routeCost (v w m p k c : ℕ) :=
  rkcost v w m p c + k*(v*(2*(p*c)+m*v+1)) + v*(k+1) + v

def batchStage (V : Type) (b : J → F) (x : V × Grid I J D → F) (t : V × Grid I J D) :=
  stage b (fun i => x (t.1,i)) t.2

theorem Routing.stages {C : Type} [Fintype W] [Fintype C] [DecidableEq V] [Nonempty J]
    (r : Routing F V W C D) {c : ℕ} (hc : Rate (axisH F I) c) (b : J → F) :
    Cost (batchStage V (I:=I) (D:=D) b) (Fintype.card (Grid I J D) *
      routeCost (Fintype.card V) (Fintype.card W) (Fintype.card J)
        (Fintype.card (Option D)) (Fintype.card C) c) := by
  have h := rank_pencil hc r.s r.left r.right b
  have k := Cost.sum (f:=fun k => pencil (I:=I) r.s (r.free k) b)
    (fun i => Aligned.cost hc b (r.compatible i))
  apply Cost.more (Cost.eq (h.add k) ?_) ?_
  rotate_left
  · simp only [Grid,Fintype.card_prod,routeCost]
    exact le_of_eq (by ring)
  · intro x t
    rw [← pencil_sum,← pencil_add]
    have eq : (fun w v => (r.left ⊚ r.right) w v + ∑ i, r.free i w v) =
        Mat.idm F V := funext fun w => funext (r.identity w)
    rw [eq,pencil_id]
    rfl

end Fast
