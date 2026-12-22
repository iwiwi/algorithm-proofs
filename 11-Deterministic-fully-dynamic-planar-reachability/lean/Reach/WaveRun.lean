module
public import Reach.WaveStep

@[expose] public section

/-! Uniform RAM term for ordered, labeled reachability search. The cost includes the table construction even on an empty seed list. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
open Wave
variable [Store X] {E : I → Arcs} {u : I → Queue X} {L : I → Seeds X}

variable {Γ : Env I} {s t : I → Nat}

theorem Quick.wave_run (h : Quick Γ E) (d : Quick Γ (fun i => Alg.group (E i))) (v : Quick Γ u) :
    Makes Γ (fun i => Wave.finish (E i) (u i))
      (fun i => (E i).length + (u i).2.length) := by
  obtain ⟨c,k⟩ := h.bound.common v.bound
  let P (i : I) (q : Queue X) := valid (words (Γ.size i) c) (put q)
  have sm : BoundedOn Γ.size P := bounded.fromCases ⟨c,fun _ _ v => v⟩
  have g : Progress P (fun _ => Wave.cont) (fun i => pop (E i)) (fun i => Wave.finish (E i))
      (fun i => fee (E i)) (fun i => rank (E i)) := by
    constructor
    · intro i q y l
      refine ⟨Wave.valid_step (k i).1 (k i).2.1 y,?_,pays _ _ l⟩
      exact (Wave.finish.eq_1 (E i) q).trans (dite_eq_left l) |>.symm
    intro i q y l
    have z : q.2 = [] := List.isEmpty_iff.mp (by simpa [Wave.cont] using l)
    rw [fee,z]; exact Nat.zero_le _
  apply while_do v sm (fun i => (k i).2.2) g
  · intro J Δ π w p r f
    exact r.second.isEmpty.neg
  · intro J Δ π w p r f
    exact (p.get d).wave_step r
  · intro J Δ π w p r f
    exact (r.first.congr (by
      intro j; dsimp only; rw [Wave.finish.eq_1,dite_eq_right (Bool.eq_false_iff.mp (f j).2)])).cost _
  · refine ⟨2,fun i => ?_⟩
    have l := List.length_filter_le (fun z => !((u i).1.get z.1).isSome) (E i)
    have m := bill_double (Γ.size i) 0 ((E i).length + (u i).2.length)
    have n := bill_double (Γ.size i) 1 ((E i).length + (u i).2.length)
    have w := billed (Γ.size i) 0 ((E i).length + (u i).2.length)
    unfold rank active; dsimp only; simp only [Nat.zero_add,Nat.reduceAdd] at m n; omega
  · exact fun _ => rfl

theorem Quick.search (h : Quick Γ E) (r : Quick Γ L) :
    Makes Γ (fun i => Wave.search (E i) (L i))
      (fun i => (E i).length + (L i).length) := by
  apply (h.group.relax (b:=fun i => (E i).length + (L i).length)
    (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p d
  exact (p.get h).wave_run d ((leaf _).pair (p.get r))

theorem Quick.reach (h : Quick Γ E) (x : Quick Γ s) (y : Quick Γ t) :
    Makes Γ (fun i => Wave.reach (E i) (s i) (t i)) (fun i => (E i).length) := by
  apply (h.search ((x.pair (flag _ true)).cons (empty _))).letFast (Soft.point (fun _ => Nat.le_refl _))
  intro J Δ π p d
  exact (d.get (p.get y)).isSome.cost _


end Reach.Alg
