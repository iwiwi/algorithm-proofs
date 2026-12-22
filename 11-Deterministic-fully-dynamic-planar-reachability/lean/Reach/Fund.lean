module
public import Reach.Lines

@[expose] public section

/-! Charge a missing internal subtree to its first vertex. Separate
components cannot spend the same occurrence in the funding list. -/
namespace Reach.Tape.Layout
variable {bank : Cache} {l : Layout}

theorem internal_count (p : Consistent bank) (l : Layout) (t : l.internalNode) :
    edits bank l ≤ 3*(misses bank l).length := by
  classical
  cases l with
  | leaf => contradiction
  | fork a c =>
    by_cases h : cached bank (.fork a c)
    · rw [free p h]; exact Nat.zero_le _
    rw [misses,ite_eq_right h,List.length_cons,List.length_append,edits]
    have := account p (c false)
    have := account p (c true)
    have b : newNode bank (.fork a c) ≤ 1 := by rw [newNode]; split <;> decide
    omega

end Reach.Tape.Layout

namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {t w : VertexTree V} {l : Layout} {T : List (VertexTree V)}

theorem Occurs.valid (a : Occurs t w) (r : w.valid p S) : t.valid p S := by
  induction a with
  | here => exact r
  | under b _ ih => exact ih (r.2.2 b)

theorem pin_in_layout (a : t.valid p S) (N : V → Nat) :
    (render N t).area (N (pin t)) = true := by
  rw [render,VertexTree.display_area]
  exact tag_on.mpr ⟨_,rfl,pin_in t a⟩

theorem payment_list (h : SavedRoots N B old) (ok : Consistent old)
    (d : ∀ t, diff B C t → t ∈ T) (r : ∀ x, (C x).valid p S)
    {x : V} (e : l = render N (C x)) (u : l.Partition) (w : l.internalNode) :
    edits old l ≤ 3*dirt (T.map (N ∘ pin)) l := by
  classical
  let F := T.filter (l.area ∘ N ∘ pin)
  have cost : Budget (fun k => k ∈ Layout.misses old l) F.length := by
    refine ⟨F.map (render N),by simp,?_⟩
    intro k m
    have t := u.inherits (Layout.missed m).1
    rw [e] at m
    obtain ⟨a,o,rfl⟩ := disappearing h ok m
    obtain ⟨v,occ⟩ := o.1
    have z := t.2 _ (pin_in_layout (occ.valid (r v)) N)
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨d a o,z⟩,rfl⟩
  have g := by_list (u.distinct old) cost (fun _ m => m)
  rw [dirt,List.filter_map,List.length_map]
  exact Nat.le_trans (Layout.internal_count ok _ w) (Nat.mul_le_mul_left _ g)

omit [DecidableEq V] in
theorem internal_root {z : c.Tree} (t : z.set = ones) : (c.shape z).internalNode := by
  obtain ⟨e⟩ := c.root
  cases z with
  | leaf v =>
    have u : (e,true) = v := of_decide_eq_true (congrFun t (e,true))
    have w : (e,false) = v := of_decide_eq_true (congrFun t (e,false))
    have := u.trans w.symm
    exact (Bool.false_ne_true (congrArg Prod.snd this.symm)).elim
  | fork => exact True.intro

end Reach.Pairs
