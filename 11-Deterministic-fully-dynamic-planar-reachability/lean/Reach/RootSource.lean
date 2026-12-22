module
public import Reach.RootInput

@[expose] public section

/-! A constant times the original input size suffices before logarithmic costs, including zero and one vertices. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A B : I → State} {Z : I → Call} {U : I → Nat} {G : I → Wave.Arcs}
  {W : I → List Nat} {D : I → Tree LR.Key}

open Process

theorem make_sym (e : Quick Γ G) :
    Makes Γ (fun i => sym (G i)) (fun i => (G i).length) :=
  Hub.combine (e.cost _) (e.map (m:=fun _ => Prod.swap) (fun _ _ _ _ _ q => q.second.pair q.first))
    (Soft.point (fun _ => Nat.le_succ _))

theorem raw_length_le (f : Source) : f.raw.length ≤ 7*f.n := by
  rw [Source.raw,raw_length]; exact Routine.legal_records _ _ f.distinct f.legal

theorem raw_soft : Soft cold (fun f => f.raw.length) coldCost :=
  ((tinyConst cold 7).multiplied coldCost).weaken raw_length_le

theorem sym_count (f : Source) :
    (sym f.raw).length + (List.range f.n).length ≤ 15*f.n := by
  rw [sym_length,List.length_range]; have := raw_length_le f; omega

theorem charged : Makes cold memory coldCost := by
  apply ((make_sym cold_raw).slow raw_soft).join
  intro J Δ π p e
  apply (p.lift cold_n.range).join
  intro K Ω ρ q w
  have u := p.compose q
  exact (make_atlas (q.get e) w
    ((u.small (((constant cold 15).mul cold_n).bound)).le (fun _ => sym_count _))).slow
      (Soft.reindex u (((tinyConst cold 15).multiplied coldCost).weaken sym_count))

end Reach.DF
