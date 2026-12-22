module

public import RangeMode.AgFixedTail

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin Ladder

theorem localN (a : Band.Params) {k : Nat} (hk : k≤1024) : a.B*a.Z^k≤a.N := by
  rw [Nat.mul_comm,←a.QB]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (a.power hk) (Nat.le_trans a.strong a.BQ))

theorem localMono (a : Band.Params) {j k : Nat} (hk : j≤k) : a.B*a.Z^j≤a.B*a.Z^k :=
  Nat.mul_le_mul_left _ (a.power hk)

variable {I : Type} {e : Env I} {a : I → Band.Params}
  {j : I → Nat} {u : I → Tint.Family}

theorem FamilyPlan.capLimit (h : FamilyPlan e a j u) (i : I) :
    (h.kit i).smallCap≤(a i).B*(a i).Z^4 := by
  have ht : 2^(h.kit i).d≤(a i).Z :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (h.kit i).hd)
      (Nat.le_trans (Nat.le_of_eq (binT (a i))) (a i).tiny)
  have hz : 33≤(a i).Z^2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (a i).wide 2)
  have hh : 2^(2*(h.kit i).d)≤(a i).Z^2 := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left ht _
  rw [Clip.Kit.smallCap,←Nat.mul_assoc,Nat.mul_comm _ (h.kit i).B]
  exact Nat.mul_le_mul_left _ (Zpower_le _ hz hh)

theorem FamilyPlan.smallCap (h : FamilyPlan e a j u) :
    Know e (fun i => (h.kit i).smallCap) :=
  h.stats.small.know (h.nat (fun i => Nat.le_trans (h.capLimit i) (localN _ (by decide))))

theorem FamilyPlan.usedLimit (h : FamilyPlan e a j u) (i : I) (v : Meet.Lists) (s : Tape) :
    Tint.used (h.kit i) v s≤(a i).B*(a i).Z^3 := by
  have hx : total (h.kit i).groups (Tint.line (h.kit i) v s)≤
      (h.kit i).groups*(a i).Z^2 :=
    total_bound (fun _ _ => h.lineLimit i _ _)
  apply Nat.le_trans (Nat.add_le_add_left hx _)
  rw [Nat.add_comm,←Nat.mul_succ]
  exact scale_by _ (a i).bins.count_le (Nat.le_refl _)

theorem FamilyPlan.usedSpace (h : FamilyPlan e a j u) (i : I) (v : Meet.Lists) (s : Tape) :
    Tint.used (h.kit i) v s≤(a i).W :=
  Nat.le_trans (h.usedLimit i v s) (Nat.le_trans (localN _ (by decide)) (a i).NW)

end RangeMode.AG
