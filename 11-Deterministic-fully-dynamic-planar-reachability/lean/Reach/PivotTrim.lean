module
public import Reach.PivotEmit

@[expose] public section

/-! Implementing the two-sided reachability test that removes private vertices not needed by the child. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {v w : I → List Nat} {A B : I → Wave.Arcs}
  {p x y z a b n m : I → Nat} {Q : I → Tree Nat} {D : I → PairTable}
  {s t : I → Option Nat} {u : I → Bool}
variable {pos : I → Nat → Nat} {F G : I → Column}
  {d e : I → Hit} {r q : I → Option Hit} {o : I → Choice}

theorem make_starts (h : Access Γ pos) (r : Quick Γ v) :
    Makes Γ (fun i => allAt (pos i) (v i)) (fun i => (v i).length) :=
  r.map (m:=fun i x => (0,pos i x))
    (fun _ _ _ p _ z => (constant _ 0).pair (h _ _ _ p z))

theorem make_trim (q : Quick Γ l) (h : Access Γ pos) (r : Quick Γ v) :
    Makes Γ (fun i => restrictTo (l i) (pos i) (v i)) (fun i => (l i).length + (v i).length) := by
  let m i := (l i).length + (v i).length
  apply ((make_starts h r).relax (b:=m) (fun i => Nat.le_add_left ..)).join
  intro J Δ π p g
  apply (((make_ahead (p.get q) g).pair (make_behind (p.get q) g)).relax
    (b:=fun j => m (π j)) (by intro i; simp [m,allAt])).join
  intro K Ω ρ u t
  apply (((p.compose u).get q).filter
    (m:=fun i => eligible (keep (l (π (ρ i))) (pos (π (ρ i))) (v (π (ρ i))))) _).relax
  · exact fun _ => Nat.le_add_right ..
  intro M Ξ σ x d _ z
  have fast {y : M → Nat} (s : Quick Ξ y) :
      Quick Ξ (fun i => keep (l (π (ρ (σ i)))) (pos (π (ρ (σ i)))) (v (π (ρ (σ i)))) (y i)) :=
    ((((d.get t).first.get s).isSome).both ((d.get t).second.get s).isSome).congr
      (by intro i; simp only [ahead_eq _ (startsAt ..),behind_eq _ (startsAt ..),keep])
  exact (fast z.first).both (fast z.second.first)

theorem fast_marks (q : Quick Γ (fun i => accumulate (v i))) :
    Access Γ (fun i => marks (v i)) :=
  fun _ _ _ p z => (((p.get q).first.get z).isSome).congr (by
    intro i
    apply Bool.eq_iff_iff.mpr
    exact ((seen_accumulate _).1 _).trans marked.symm)

theorem make_marks (r : Quick Γ v) :
    Makes Γ (fun i => accumulate (v i)) (fun i => (v i).length) := by
  have h : Copies insertNew := by
    intro b l t x g z
    unfold insertNew
    split
    · exact g
    exact ⟨Tree.valid_set (v:=some true) l g.1 ⟨l,l⟩ _,l,z,g.2⟩
  exact r.foldCopy ((leaf _).pair (empty _)) h (fun _ _ _ t x =>
    (t.first.get x).isSome.ifTrue t
      ((t.first.set x (flag _ true).some).pair (x.cons t.second)))

end Reach.Sweeps
