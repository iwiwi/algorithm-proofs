module
public import Reach.Maximal

@[expose] public section

/-! Handshaking and the leaf count by original edge labels. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

variable [DecidableEq V]

def deg (p : Ends V E) (L : List E) (v : V) := (star p v L).length

theorem deg_pos (m : e ∈ L) (l : meets p e x) : 0 < deg p L x :=
  List.length_pos_of_mem ((star_mem _ _ _ _).mpr ⟨m,l⟩)

theorem edge_at (h : 0 < deg p L x) : ∃ e, e ∈ L ∧ meets p e x := by
  obtain ⟨e,m⟩ := List.exists_mem_of_length_pos h
  exact ⟨e,(star_mem _ _ _ _).mp m⟩

def sumAt (U : List V) (g : V → Nat) := (U.map g).sum

omit [DecidableEq V] in
theorem sum_plus (U : List V) (g h : V → Nat) :
    sumAt U (fun x => g x + h x) = sumAt U g + sumAt U h := by
  unfold sumAt
  induction U with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_one (u : U.Nodup) (x : V) :
    sumAt U (fun v => if x = v then 1 else 0) = if x ∈ U then 1 else 0 := by
  induction U with
  | nil => simp [sumAt]
  | cons y l ih =>
    obtain ⟨e,t⟩ := List.nodup_cons.mp u
    change (if x = y then 1 else 0)+sumAt l _ = _
    rw [ih t]
    by_cases k : x = y
    · simp [k,e]
    simp [k]

theorem degree_sum (u : Universe U) (p : Ends V E) (L : List E) :
    sumAt U (deg p L) = 2*L.length := by
  induction L with
  | nil =>
    clear u
    induction U with
    | nil => rfl
    | cons a v ih => exact (Nat.zero_add _).trans ih
  | cons e l ih =>
    have eq : deg p (e::l) = fun v =>
        (if (p e).1 = v then 1 else 0) + (if (p e).2 = v then 1 else 0) + deg p l v := by
      funext v
      by_cases h : (p e).1 = v <;> by_cases g : (p e).2 = v <;> simp [deg,star,h,g] <;> omega
    rw [eq,sum_plus,sum_plus,sum_one u.unique,sum_one u.unique,ite_eq_left (u.all _),
      ite_eq_left (u.all _),ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def alive (p : Ends V E) (L : List E) (x : V) := decide (0 < deg p L x)
def isLeaf (p : Ends V E) (L : List E) (x : V) := decide (deg p L x = 1)
def high (p : Ends V E) (L : List E) (x : V) := decide (3 ≤ deg p L x)

theorem tally (U : List V) (p : Ends V E) (L : List E) :
    (U.filter (high p L)).length + 2*(U.filter (alive p L)).length ≤
      sumAt U (deg p L) + (U.filter (isLeaf p L)).length := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    change _ ≤ deg p L x + sumAt l _ + _
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    rcases Nat.lt_or_ge (deg p L x) 3 with h|h
    · have : deg p L x = 0 ∨ deg p L x = 1 ∨ deg p L x = 2 := by omega
      rcases this with z|z|z <;>
        simp only [high,alive,isLeaf,z,decide_true] at ih ⊢ <;>
        simp at ih ⊢ <;> omega
    have a : 0 < deg p L x := by omega
    have k : deg p L x ≠ 1 := by omega
    have u : high p L x = true := decide_eq_true h
    have v : alive p L x = true := decide_eq_true a
    have l : isLeaf p L x = false := decide_eq_false k
    simp [u,v,l]; omega

end Reach.Pairs
