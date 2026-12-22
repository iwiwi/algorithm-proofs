module
public import Reach.Levels

@[expose] public section

/-! Assemble all portal initialization obligations from a single finite
subcubic Euler map. The list of horizontal forest labels is charged by the
actual number of faces in the selected residue class. -/
namespace Reach.Flux
open Portal

variable {F E : Type} {d : Ends F E} {L W : List E} {U : List F} {f : F → F}

def sites (C : Choices F E) := C.map Prod.snd

variable [DecidableEq F]

theorem used_site {C : Choices F E} (o : Order d C) {v : F} (m : v ∈ sites C) :
    ∃ e, e ∈ names C ∧ meets d e v := by
  induction o with
  | nil => simp [sites] at m
  | @cons e w C _ leaf _ _ ih =>
    change v ∈ w :: sites C at m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨e,.head _,?_⟩
      by_cases eq : v = (d e).1
      · exact .inl eq
      by_cases h : v = (d e).2
      · exact .inr h
      simp [column,plus,unit,eq,h] at leaf
    · obtain ⟨a,k,p⟩ := ih m
      exact ⟨a,.tail _ k,p⟩

theorem sites_unique {C : Choices F E} (o : Order d C) : (sites C).Nodup := by
  induction o with
  | nil => exact .nil
  | cons _ _ miss tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro m
    obtain ⟨e,k,t⟩ := used_site tail m
    exact miss _ k t

theorem expand_forest (all : Universe U) (reps : Reps (whole d L) f) (R : List F)
    (C : Choices F E) (roots : ∀ x, f x ∈ R) (nd : R.Nodup) (o : Order d C)
    (kept : names C ⊆ L)
    (locality : ∀ e, e ∈ names C → ∀ v, meets d e v → v ∈ R)
    (reach : ∀ x, x ∈ R → Path (whole d (names C)) x (f x)) :
    ∃ T, Order d T ∧ names T ⊆ L ∧ ∀ x, Path (whole d (names T)) x (f x) := by
  by_cases done : ∀ x, x ∈ R
  · exact ⟨C,o,kept,fun x => reach _ (done x)⟩
  obtain ⟨y,miss⟩ := Classical.not_forall.mp done
  have cap := Same.smaller (List.nodup_cons.mpr ⟨miss,nd⟩)
    (show y::R ⊆ U from fun x _ => all.all x)
  obtain ⟨e,u,v,edge,pair,used,new⟩ :=
    leave (S := fun z => z ∈ R) (roots y) miss (back (symmetric d _) (reps.path y))
  have diff : v ≠ u := fun eq => new (eq.symm ▸ used)
  have leaf : column d e v = true := by
    rcases pair with k|k <;> simp [column,plus,unit,k,diff]
  have refuse : ∀ a, a ∈ names C → ¬meets d a v :=
    fun a m w => new (locality a m _ w)
  have fresh : e ∉ names C := fun m => refuse e m (meet_edge pair).2
  refine expand_forest all reps (v::R) ((e,v)::C) (fun x => .tail _ (roots x))
    (List.nodup_cons.mpr ⟨new,nd⟩) (.cons fresh leaf refuse o) ?_ ?_ ?_
  · intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact edge
    · exact kept m
  · intro a m x t
    rcases List.mem_cons.mp m with rfl|m
    · unfold meets at t
      rcases pair with k|k <;> rw [k] at t <;> rcases t with rfl|rfl <;>
        first | exact List.Mem.head _ | exact List.Mem.tail _ used
    · exact .tail _ (locality _ m _ t)
  · have prior (x) (m : x ∈ R) : Path (whole d (names ((e,v)::C))) x (f x) :=
      (reach _ m).expand (fun _ _ ⟨a,k,j⟩ => .edge ⟨a,.tail _ k,j⟩)
    intro x m
    rcases List.mem_cons.mp m with k|m
    · rw [k,← reps.same u v ⟨e,edge,pair⟩]
      exact (Path.edge ⟨e,.head _,pair.symm⟩).trans (prior u used)
    · exact prior _ m
termination_by U.length-R.length
decreasing_by rw [List.length_cons] at cap ⊢; omega

theorem span_reps (all : Universe U) (reps : Reps (whole d L) f) :
    ∃ T, Order d T ∧ names T ⊆ L ∧ ∀ x, Path (whole d (names T)) x (f x) := by
  let R := U.filter (fun x => decide (f x = x))
  have roots (x) : f x ∈ R := List.mem_filter.mpr ⟨all.all _,decide_eq_true (reps.fix x)⟩
  apply expand_forest all reps R [] roots (all.unique.sublist List.filter_sublist) .nil
  · simp [names]
  · simp [names]
  · intro x m
    have eq := of_decide_eq_true (List.mem_filter.mp m).2
    rw [eq]
    exact .nil

theorem charge_sites {C : Choices F E} {i R : Nat} {level : F → Nat}
    (all : Universe U) (o : Order d C) (sub : names C ⊆ selected d L level R i) :
    (names C).length ≤ (bucket U level R i).length := by
  have valid : sites C ⊆ bucket U level R i := by
    intro x m
    obtain ⟨e,k,meet⟩ := used_site o m
    have z := of_decide_eq_true (List.mem_filter.mp (sub k)).2
    apply List.mem_filter.mpr
    refine ⟨all.all _,decide_eq_true ?_⟩
    rcases meet with a|a
    · rw [a]; exact z.1
    · rw [a,←z.2]; exact z.1
  simpa [names,sites] using Same.smaller (sites_unique o) valid

variable {V : Type} [DecidableEq V] [DecidableEq E] {p : Ends V E} {vertices : List V}

theorem Sphere.initialize (s : Sphere p d L vertices U) (sub : Cubic p L)
    {R : Nat} (positive : 0 < R) (r : F) :
    ∃ level i f A C,
      Levels (whole d L) r level ∧ i < R ∧
      Order d C ∧ names C ⊆ selected d L level R i ∧
      R*(names C).length ≤ U.length ∧ (∀ x, Path (whole d (names C)) x (f x)) ∧
      (∀ e, e ∈ names C → f (d e).1 = f (d e).2) ∧
      Ready (whole d L) A (fun x => f x = x) level f r R := by
  obtain ⟨level,lev⟩ := levels (symmetric d L) (s.dualConnected r)
  obtain ⟨i,l,low⟩ := sparse U level positive
  obtain ⟨f,k⟩ := Portal.reps (symmetric d (selected d L level R i))
  obtain ⟨same,fiber,join⟩ := setup k
  obtain ⟨A,state⟩ := s.portal sub lev l k.fix same fiber join
  obtain ⟨C,order,inclusion,reach⟩ := span_reps s.faces k
  have le := charge_sites s.faces order inclusion
  exact ⟨level,i,f,A,C,lev,l,order,inclusion,Nat.le_trans (Nat.mul_le_mul_left R le) low,reach,
    fun e m => k.same _ _ ⟨e,inclusion m,.inl rfl⟩,state⟩

end Reach.Flux
