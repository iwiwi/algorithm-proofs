module
public import Reach.Restriction

@[expose] public section

/-! The complementary split survives arbitrary edge deletions, even
ones disconnecting the retained drawing. -/
namespace Reach.Flux

variable {V F J E : Type} {p : Ends V E} {d : Ends F E} {L A B : List E}
    {keep : E → Bool} {i : F → J}
    [DecidableEq E] [DecidableEq V] [DecidableEq F]

theorem redundant {e : E} {K : PredV E}
    (pl : Plane p d L) (m : e ∈ L) (eEnds : Path (whole p A) (p e).1 (p e).2)
    (sub : A ⊆ L) (out : e ∉ A) (rest : ∀ x, K x → x ∈ L ∧ x ≠ e ∧ x ∉ A)
    (walk : Path (links d K) (d e).1 (d e).2) : False := by
  obtain ⟨s,eq,k⟩ := along d pl.distinct (fun _ h => (rest _ h).1) walk
  have flat : balance d L (plus s (unit e)) = zero := by
    rw [sum,eq,pulse _ pl.distinct m]
    exact plus_self _
  obtain ⟨c,w⟩ := pl.zero flat
  have quiet : ∀ a, a ∈ A → delta p c a = false := by
    intro a j
    have off : s a = false := by
      have off : ¬s a = true := fun t => (rest _ (k _ t)).2.2 j
      simpa using off
    have ne : a ≠ e := fun t => out (t ▸ j)
    rw [← w _ (sub j)]
    simp [plus,unit,ne,off]
  have same := constant quiet eEnds
  have off : s e = false := by
    have off : ¬s e = true := fun t => (rest _ (k _ t)).2.1 rfl
    simpa using off
  have bad := w e m
  simp [plus,off,unit,delta,same] at bad

theorem dual_independent {e : E}
    (pl : Plane p d L) (cl : Collapse d L keep i)
    (part : (L.filter keep).Perm (A++B)) (reach : Spans p A (L.filter keep))
    (m : e ∈ B)
    (path : Path (links (relabel d i) (fun x => x ∈ B ∧ x ≠ e))
             (i (d e).1) (i (d e).2)) : False := by
  have nd := List.nodup_append.mp (part.nodup_iff.mp (pl.distinct.sublist List.filter_sublist))
  have marks (x) (h : x ∈ B) :=
    List.mem_filter.mp (part.symm.subset (List.mem_append.mpr (Or.inr h)))
  have active (x) (h : x ∈ A) :=
    List.mem_filter.mp (part.symm.subset (List.mem_append.mpr (Or.inl h)))
  have outside (x) (h : x ∈ B) : x ∉ A := fun j => nd.2.2 x j x h rfl
  let K (x) := x ∈ L ∧ x ≠ e ∧ x ∉ A
  have deleted (x) (hit : x ∈ L) (bit : keep x = false) : K x := by
    refine ⟨hit,?_,?_⟩
    · intro eq; subst x; rw [(marks e m).2] at bit; contradiction
    · intro t; rw [(active _ t).2] at bit; contradiction
  refine redundant (A := A) (K := K) pl (marks e m).1
    (reach _ (List.mem_filter.mpr (marks e m))) (fun _ j => (active _ j).1)
    (outside e m) (fun _ h => h) (lift_identified cl deleted ?_)
  exact path.expand (fun _ _ ⟨x,t,j⟩ => .edge ⟨x,⟨(marks x t.1).1,t.2,outside x t.1⟩,j⟩)

variable [DecidableEq J] {U : List V} {W : List J}

theorem Plane.erase (pl : Plane p d L) (cl : Collapse d L keep i)
    (u : Universe U) (w : Universe W) :
    Plane p (relabel d i) (L.filter keep) := by
  obtain ⟨C,ord,sub,reach⟩ := any_forest p (L.filter keep) u
  obtain ⟨D,part⟩ := take_labels (nodup ord) sub
  obtain ⟨H,ac,inside,all⟩ := any_forest (relabel d i) D w
  have nd := (List.nodup_append.mp
    (part.nodup_iff.mp (pl.distinct.sublist List.filter_sublist))).2.1
  have back : D ⊆ names H := by
    intro e m
    apply Classical.byContradiction
    intro miss
    apply dual_independent pl cl part reach m
    exact (all _ m).expand (fun _ _ ⟨x,k,j⟩ =>
      .edge ⟨x,⟨inside k,fun eq => miss (eq ▸ k)⟩,j⟩)
  have len := Nat.le_antisymm (Same.smaller (nodup ac) inside) (Same.smaller nd back)
  have cover := exact_list (nodup ac) inside len
  exact ⟨pl.distinct.sublist List.filter_sublist,pl.rotation.erase cl,names C,names H,
      part.trans (cover.append_left _),⟨C,ord,rfl⟩,⟨H,ac,rfl⟩⟩

theorem Sphere.restrict {R : List F} {Z : Type} [DecidableEq Z]
    (map : Sphere p d L U R) (cl : Collapse d L keep i)
    (w : Universe W) {j : V → Z} (hj : Inject j) :
    Plane (relabel p j) (relabel d i) (L.filter keep) := by
  obtain ⟨x,_⟩ := w.root
  letI : Nonempty J := ⟨x⟩
  exact (map.plane.erase cl map.vertices w).map hj

end Reach.Flux
