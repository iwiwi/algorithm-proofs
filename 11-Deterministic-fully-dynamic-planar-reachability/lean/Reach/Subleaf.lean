module
public import Reach.Subsphere
public import Reach.Corners

@[expose] public section

/-! Every singleton lifts to an induced star with at most three
edges. Its cut also has at most three members. -/
namespace Reach.Thirds
open Flux Tape Boundary
variable {V E : Type} [DecidableEq V] [DecidableEq E] {p : Ends V E} {L : List E}

omit [DecidableEq E] in
theorem single_spokes (ne : simpleEnds p) (v : V) (L : List E) :
    (rails L).filter (internal (ends p) (area p (unit v))) =
      (star p v L).map (pin p v) := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    change List.filter _ (.inl (e,false):: .inr e :: .inl (e,true) :: rails l) = _
    by_cases m : (p e).1 = v
    · have t : (p e).2 ≠ v := fun h => ne e (m.trans h.symm)
      simp [internal,area,ends,site,owner,unit,m,t,star,pin] at ih ⊢
      exact ih
    · by_cases t : (p e).2 = v <;>
        simp [internal,area,ends,site,owner,unit,m,t,star,pin] at ih ⊢ <;>
        exact ih

omit [DecidableEq E] in
theorem small_cut {W : Nat} (c : Cubic p L) (all : ∀ e, e ∈ L) (v : V) (w : 3 ≤ W) :
    Budget (cut p (unit v)) W := by
  refine ⟨star p v L,Nat.le_trans (c v) w,?_⟩
  intro e k
  refine (star_mem _ _ _ _).mpr ⟨all _,?_⟩
  by_cases h : (p e).1 = v
  · exact .inl h.symm
  · by_cases m : (p e).2 = v
    · exact .inr m.symm
    · exact False.elim (k (by simp [unit,h,m]))

theorem leaf_flat (v : V) (ne : simpleEnds p) (L : List E) :
    exactGradients (ends p) ((rails L).filter (internal (ends p) (area p (unit v)))) := by
  rw [single_spokes ne]
  apply Tape.spokes
  rintro _ m
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  let x : Dart E := (e,decide ((p e).2 = v))
  refine ⟨.inr x,by simp [pin,ends],.inr rfl,?_⟩
  rintro _ t k
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp t
  rcases k with h|h
  · exact nomatch h
  · exact congrArg Sum.inl (Sum.inr.inj h).symm

omit [DecidableEq E] in
theorem leaf_induced (p : Ends V E) (all : ∀ e, e ∈ L) (v : V) :
    induced (ends p) (rails L) (area p (unit v)) := by
  let H := whole (ends p) ((rails L).filter (internal (ends p) (area p (unit v))))
  have start (z : Point V E) (on : area p (unit v) z = true) :
      Path H (.inl v) z := by
    cases z with
    | inl w =>
      simp [area,owner,unit] at on
      have on := of_decide_eq_true on
      subst w; exact .nil
    | inr x =>
      simp [area,owner,unit] at on
      have on := of_decide_eq_true on
      exact .edge ⟨.inl x,List.mem_filter.mpr ⟨rails_all all _,
        by simp [internal,ends,area,owner,unit,on]⟩,.inl (by simp [ends,on])⟩
  exact fun x y u m => (reverse (start x u)).trans (start y m)

theorem one_leaf {W : Nat} (t : PredV E) (ne : simpleEnds p) (c : Cubic p L)
    (all : ∀ e, e ∈ L) (v : V) (w : 3 ≤ W) :
    Shape (ends p) (rails L) (tree t) W (area p (unit v)) 1 0 := by
  refine .leaf ⟨.inl v,by simp [area,owner,unit]⟩ (leaf_induced p all v)
    (slots_distinct _ _) (boundary (small_cut c all v w)) ?_ (leaf_flat v ne L)
  rw [single_spokes ne,List.length_map]
  exact c _

end Reach.Thirds
