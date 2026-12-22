module
public import Reach.InitialGroups

@[expose] public section

/-! If a component is carried over unchanged and its old logical
layout is still current, retain the exact old archive. No lookup
or traversal is charged for an untouched root in this case. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}

theorem Collection.get (src : Collection N B o G old bank pay work time) (m : g ∈ G) :
    ∃ v a, ∃ l : g.c.Saved v a, loaded N B g v a l ∧ cached old (g.c.shape v) ∧
      bank l.info.layout l.info.records := by
  induction src with
  | empty => contradiction
  | @add f G v a l _ _ _ _ _ _ _ b _ _ ih =>
    rcases List.mem_cons.mp m with eq|u
    · subst f
      refine ⟨_,_,l,b,cache_or.mpr (.inl (Layout.stored.mpr (Layout.top _))),.inl ?_⟩
      cases l.info <;> simp [Archive.bank]
    obtain ⟨v,a,l,r,f,x⟩ := ih u
    exact ⟨_,_,l,r,cache_or.mpr (.inr f),.inr x⟩

theorem Collection.keep (src : Collection N B o G old bank pay work time) (m : g ∈ G)
    (ok : Consistent old) {v : g.c.Tree} (top : v.set = ones)
    (eq : ∀ x, g.c.shape v = render N (C (g.port x))) (z : edits old (g.c.shape v) = 0) :
    ∃ w a, ∃ l : g.c.Saved w a, loaded N C g w a l ∧ spent g.c w a l bank 0 0 := by
  obtain ⟨w,a,l,r,f,x⟩ := src.get m
  have t : g.c.shape w = g.c.shape v :=
    ok.single _ _ f (no_edits ok z) (by
      rw [Component.shape,Component.shape,VertexTree.display_area,VertexTree.display_area,l.top,top])
  exact ⟨_,_,l,⟨r.1,r.2.1,fun y => t.trans (eq y)⟩,.inr ⟨rfl,rfl,x⟩⟩

open Classical in
noncomputable def introduced (G : List (Group n V E)) (g : Group n V E) :=
  if g ∈ G then 0 else 1

noncomputable def introducedAll (G H : List (Group n V E)) :=
  (H.map (introduced G)).sum

theorem rate_pos (n : Nat) : 0 < rateStep n := by
  have z (j) : 0 < scale (6*n) j := Nat.pow_pos (by unfold Model.logScale; omega)
  exact Nat.mul_pos (Nat.mul_pos (by decide) (z _))
    (Nat.mul_pos (by decide) (Nat.mul_pos (z _) (radius_pos _)))

omit [DecidableEq V] in
theorem visit_cost {H : Nat} (d : time ≤ work+1)
    (b : work ≤ (H+k)*rateStep n) (u : g ∈ G → H ≠ 0) :
    time ≤ 2*((H+k)*rateStep n)+introduced G g := by
  classical
  rw [introduced]
  split
  · rename_i v
    have z := u v
    have := Nat.mul_pos (show 0 < H+k by omega) (rate_pos n)
    omega
  omega

end Reach.Pairs
