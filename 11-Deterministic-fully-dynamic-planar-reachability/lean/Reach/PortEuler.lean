module
public import Reach.PortLists

@[expose] public section

/-! Exactly one suppressed rim link per omitted central face. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

theorem port_at (a : Full f.p L) (root : Nonempty E) (v : V) :
    ∃ x, site f.p x = v := by
  obtain ⟨e⟩ := root
  have h := a (f.p e).1 v
  cases h with
  | nil => exact ⟨(e,false),rfl⟩
  | step _ u =>
    obtain ⟨b,_,s⟩ := u
    obtain ⟨x,_,_,k⟩ := as_slot s
    exact ⟨_,k⟩

theorem representative (a : Full f.p L) (root : Nonempty E) :
    ∃ j : V → Dart E, ∀ v, site f.p (j v) = v :=
  ⟨fun v => Classical.choose (f.port_at a root v),
    fun v => Classical.choose_spec (f.port_at a root v)⟩

theorem small {v : V} : ¬f.big v ↔ ∃ x, ¬f.keep x ∧ site f.p x = v := by
  constructor
  · intro h
    obtain ⟨x,g⟩ := Classical.not_forall.mp h
    obtain ⟨m,k⟩ := Classical.not_imp.mp g
    have eq := Classical.byContradiction k
    by_cases l : f.keep x
    · exact ⟨f.r x,fun c => (f.opposite l.1 eq).mp c l,(f.order.tail _).trans m⟩
    exact ⟨x,l,m⟩
  rintro ⟨x,l,rfl⟩ t
  exact l (f.kept ((f.big_at _).mp t))

theorem omitted (u : Universe U) (all : ∀ e, e ∈ L) (nd : L.Nodup) :
    ((drop f.keep (allDarts L)).map (site f.p)).Perm (drop f.big U) := by
  apply tally
  · apply map_nd ((Thirds.darts_unique nd).sublist List.filter_sublist)
    intro x l y t e
    exact f.unique_skip e (drop_in.mp l).2 (drop_in.mp t).2
  · exact u.unique.sublist List.filter_sublist
  intro v
  simp only [List.mem_map,drop_in,u.all,all_slots all,true_and]
  exact (f.small).symm

theorem euler (u : Universe U) (all : ∀ e, e ∈ L) (nd : L.Nodup)
    (eq : U.length + W.length = L.length + 2) :
    (allDarts L).length + (f.faces U W).length = (f.labels L).length + 2 := by
  have count := (f.omitted u all nd).length_eq
  rw [List.length_map] at count
  have a := take_size f.keep (allDarts L)
  have b := take_size f.big U
  rw [faces,labels,sums_size,sums_size]
  omega

theorem ports_universe (all : ∀ e, e ∈ L) (nd : L.Nodup) (root : Nonempty E) :
    Universe (allDarts L) := by
  obtain ⟨e⟩ := root
  exact ⟨Thirds.darts_unique nd,all_slots all,⟨_,all_slots all (e,false)⟩⟩

end Reach.Ports.Frame
