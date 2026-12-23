module

public import Fast.CReindex

@[expose] public section
namespace Fast.Cascade
open Mat

set_option synthInstance.maxSize 512

variable {F V X J D I : Type} [Field F] [Fintype J]

def blend (b : J → F) (M : J → Mat F X X) : Mat F X X :=
  fun i k => ∑ j, b j * M j i k

theorem blend_zero (M : J → Mat F X X) : blend (fun _ => 0) M = 0 := by
  funext i k
  simp [blend]

theorem blend_re (b : J → F) (M : J → Mat F X X) (a d : Equiv.Perm X) :
    re (blend b M) a d = blend b (fun j => re (M j) a d) := rfl

variable [Fintype X]

theorem blend_left (b : J → F) (M : J → Mat F X X) (A : Mat F X X) :
    A ⊚ blend b M = blend b (fun j => A ⊚ M j) := by
  funext i k
  simp only [mul,blend,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring

theorem blend_right (b : J → F) (M : J → Mat F X X) (A : Mat F X X) :
    blend b M ⊚ A = blend b (fun j => M j ⊚ A) := by
  funext i k
  simp only [mul,blend,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

def packet (a : Mat F V V) (b : J → F) (M : V → V → J → Mat F X X) :
    Mat F (V × X) (V × X) :=
  fun i k => blend (fun j => b j * a i.1 k.1) (M k.1 i.1) i.2 k.2

variable [Fintype V]

theorem packet_act (a : Mat F V V) (b : J → F) (M : V → V → J → Mat F X X)
    (x : V × X → F) (t : V × X) :
    act (packet a b M) x t = ∑ k : J × V, b k.1 * a t.1 k.2 *
      act (M k.2 t.1 k.1) (fun i => x (k.2,i)) t.2 := by
  simp only [act,Fintype.sum_prod_type,packet,blend,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun _ => Finset.sum_comm

variable [DecidableEq V] [Fintype D] [DecidableEq D] [DecidableEq J]
  [Fintype I] [DecidableEq I]

def full (I : Type) [Fintype I] [DecidableEq I] (d : V → Direction D)
    (a : Mat F V V) (b : J → F) :=
  packet a b (fun v w => block F I (d v).swap (d w).swap)

def mid (I : Type) [Fintype I] [DecidableEq I] (d : V → Direction D)
    (s : V → Ortho D) (a : Mat F V V) (b : J → F) :=
  packet a b (fun v w => core F I ((d v).roll (s v)) ((d w).roll (s w)))

omit [DecidableEq V] in
theorem full_act (d : V → Direction D) (a : Mat F V V) (b : J → F) :
    act (full I d a b) = pencil (I:=I) (fun v => (d v).swap) a b := by
  funext x t
  exact packet_act _ _ _ x t

omit [DecidableEq V] in
theorem mid_rate [Nonempty J] {c : ℕ} (hc : Rate (axisH F I) c)
    (d : V → Direction D) (s : V → Ortho D) (a : Mat F V V) (b : J → F) :
    Rate (mid I d s a b) (c+Fintype.card J*Fintype.card V+1) := by
  let ds := fun v => (d v).roll (s v)
  have h1 := rowMap_cost (V:=V) (fun v => inputPort_rate (J:=J) hc (ds v))
  have h2 := Cost.reduce (F:=F) (I:=J × V) (J:=V × Grid I J D)
    (fun t k => b k.1 * a t.1 k.2)
    (fun t k => (k.2,shuttle (ds k.2).swap (ds t.1).swap k.1 I t.2))
  apply ((h1.comp h2).eq ?_).more
  · simp only [Fintype.card_prod]; exact le_of_eq (by ring)
  intro x t
  rw [mid,packet_act]
  simp only [core_act,rowMap,ds]

end Fast.Cascade
