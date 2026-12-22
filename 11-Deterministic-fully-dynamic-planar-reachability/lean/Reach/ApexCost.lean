module
public import Reach.ApexBase

@[expose] public section

/-! Grouping and removing duplicates takes soft linear work. The augmentation accounts for both component discovery and the new embedding. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}
open Alg Process
noncomputable section
variable {g : Source} {x y z n : Nat}
open Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {D : I → Source} {S : I → Foil.Sheet} {A : I → Wave.Arcs} {R : Source → Nat}

theorem fast_clean (q : Quick Γ S) :
    Makes Γ (fun i => clean (S i)) (fun i => (S i).length) := by
  have a := q.map (m:=fun _ (t : Foil.Row) => (t.1,t)) (fun _ _ _ _ _ u => u.first.pair u)
  apply (a.pair (q.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ x => x.first))).join
  intro J Δ π p t
  apply ((t.first.table.relax (b:=fun j => (S (π j)).length) (by intro; simp)).pair
    ((fast_unique t.second).relax (by intro; simp))).join
  intro K Ω ρ h y
  have z := constant Ω 0
  have d := z.pair (z.pair (z.pair (z.pair (z.pair z))))
  exact (y.second.map (m:=fun i => fetch (S (π (ρ i)))) (fun _ _ _ g _ u =>
    (g.get y.first).lookup u (g.get d))).relax
    (fun _ => Nat.le_trans (unique_le _) (Nat.le_of_eq (List.length_map _)))

theorem make_spokes (h : Quick Γ (fun i => (D i).n)) (q : Quick Γ (fun i => DF.memory (D i))) :
    Makes Γ (fun i => spokes (D i)) (fun i => (D i).n) := by
  apply (h.succ.range.slow (b:=fun i => (D i).n) (Soft.point (fun _ => Nat.le_refl _))).join
  intro J Δ π p y
  apply (y.chooseMap (p:=fun j x => decide (owner (D (π j)) x = x))
    (m:=fun j x => (x,(D (π j)).n+1)) ?_ (fun _ _ _ k _ w =>
      w.pair ((p.compose k).get h.succ))).slow (Soft.point (by intro; simp))
  intro K Ω ρ k r _ a
  have d := p.compose r
  have t := (d.get q.first).lookup a (constant _ 0)
  exact (((a.lt (d.get h)).ifTrue t a).eqNat a).congr (by intro; simp [owner,DF.owner])

theorem linear (k : Nat) {b : Source → Nat} (h : ∀ g, b g ≤ k*(g.n+1)) : Soft cold b coldCost :=
  ((tinyConst cold k).times coldCost).weaken (by intro g; exact h g)

theorem make_augmented : Makes cold augmented coldCost := by
  apply DF.charged.join
  intro J Δ π p t
  have a := p.get cold_raw
  have b := p.get cold_n
  have s := make_spokes b t
  have c := Soft.reindex p DF.raw_soft
  apply (Hub.combine (a.cost _) s c).join
  intro K Ω ρ w y
  have u : Soft cold (fun g => (g.raw ++ spokes g).length) coldCost := by
    apply linear 8
    intro g; rw [List.length_append,spokes,List.length_map]
    have := DF.raw_length_le g
    have l := List.length_filter_le (fun x => decide (owner g x=x)) (List.range (g.n+1))
    rw [List.length_range] at l; omega
  have g := Soft.reindex (p.compose w) u
  apply ((DF.make_sym y).slow g).join
  intro V Ξ σ e z
  apply (z.filter (m:=fun _ => DF.proper) (fun _ _ _ _ _ h => DF.proper_fast h)).slow
  exact (Soft.reindex ((p.compose w).compose e) (u.plus u)).weaken
    (by intro; simp [DF.sym_length,Nat.two_mul])

end

end Reach.Apex
