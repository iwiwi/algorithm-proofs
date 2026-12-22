module
public import Reach.Reindex

@[expose] public section

/-! Erasing any subset of primal edges. The faces of the remaining
drawing are indexed by the components of the erased dual edges. -/
namespace Reach.Flux

variable {V F J E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
    {keep : E → Bool} {i : F → J}

structure Collapse (d : Ends F E) (L : List E) (keep : E → Bool) (i : F → J) : Prop where
  along : ∀ e, e ∈ L → keep e = false → i (d e).1 = i (d e).2
  fibers : ∀ x y, i x = i y →
    Path (links d (fun e => e ∈ L ∧ keep e = false)) x y

theorem collapse (d : Ends F E) (L : List E) (keep : E → Bool) :
    ∃ i : F → F, Collapse d L keep i := by
  obtain ⟨i,r⟩ := Portal.reps (symmetric d (L.filter fun x => !(keep x)))
  refine ⟨i,fun e m off => r.same _ _ ⟨e,by simp [m,off],.inl rfl⟩,?_⟩
  intro x y eq
  have p := r.path x
  rw [eq] at p
  exact (p.trans (reverse (r.path y))).expand (by
    rintro a b ⟨e,m,h⟩
    simp at m
    exact .edge ⟨e,m,h⟩)

theorem skip_edges {x y : F} {w : List E}
    (path : Walk d x y w) (h : Collapse d L keep i) (sub : w ⊆ L) :
    Walk (relabel d i) (i x) (i y) (w.filter keep) := by
  induction path with
  | nil => exact .nil _
  | @step a b c e w k _ ih =>
    have p := ih (fun _ m => sub (.tail _ m))
    cases t : keep e with
    | true =>
      rw [List.filter_cons,ite_eq_left t]
      exact .step (joins_map k _) p
    | false =>
      have u := h.along e (sub (.head _)) t
      have eq : i a = i b := by
        rcases k with e|e <;> rw [e] at u
        · exact u
        · exact u.symm
      rw [List.filter_cons,ite_eq_right (by simp [t]),eq]
      exact p

theorem star_filter [DecidableEq V] (p : Ends V E) (v : V) (L : List E) (keep : E → Bool) :
    star p v (L.filter keep) = (star p v L).filter keep := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    cases a : keep e <;> by_cases h : (p e).1 = v <;> by_cases b : (p e).2 = v <;>
      simp [star,h,b,a,ih]

theorem Rotation.erase [DecidableEq V] (rot : Rotation p d L) (h : Collapse d L keep i) :
    Rotation p (relabel d i) (L.filter keep) := by
  intro x
  obtain ⟨f,w,a,b⟩ := rot x
  refine ⟨i f,w.filter keep,skip_edges a h ?_,?_⟩
  · exact fun _ m => ((star_mem _ _ _ _).mp (b.subset m)).1
  · rw [star_filter]
    exact b.filter keep

variable {K : PredV E}

theorem lift_identified {x y : F} (h : Collapse d L keep i)
    (old : ∀ e, e ∈ L → keep e = false → K e)
    (path : Path (links (relabel d i) K) (i x) (i y)) :
    Path (links d K) x y := by
  have within (x y) (eq : i x = i y) : Path (links d K) x y :=
    (h.fibers x y eq).expand (fun _ _ ⟨e,m,j⟩ => .edge ⟨e,old e m.1 m.2,j⟩)
  suffices ∀ z, Path (links (relabel d i) K) (i x) z →
      ∀ u, i u = z → Path (links d K) x u from this _ path _ rfl
  intro z p
  induction p with
  | nil => exact fun u eq => within _ _ eq.symm
  | @step a b _ edge ih =>
    rintro u eq
    obtain ⟨e,k,j⟩ := edge
    rcases j with g|g
    · have a1 : i (d e).1 = a := congrArg Prod.fst g
      have a2 : i (d e).2 = b := congrArg Prod.snd g
      exact ((ih _ a1).step ⟨e,k,.inl rfl⟩).trans (within _ _ (a2.trans eq.symm))
    · have b1 : i (d e).1 = b := congrArg Prod.fst g
      have b2 : i (d e).2 = a := congrArg Prod.snd g
      exact ((ih _ b2).step ⟨e,k,.inr rfl⟩).trans (within _ _ (b1.trans eq.symm))

theorem any_forest [DecidableEq V] {U : List V} (p : Ends V E) (L : List E)
    (u : Universe U) : ∃ C, Order p C ∧ names C ⊆ L ∧ Spans p (names C) L := by
  obtain ⟨f,r⟩ := Portal.reps (symmetric p L)
  obtain ⟨C,o,s,h⟩ := span_reps u r
  refine ⟨C,o,s,?_⟩
  intro e m
  have eq := r.same _ _ (show whole p L (p e).1 (p e).2 from ⟨e,m,.inl rfl⟩)
  have a := h (p e).1
  rw [eq] at a
  exact a.trans (reverse (h _))

end Reach.Flux
