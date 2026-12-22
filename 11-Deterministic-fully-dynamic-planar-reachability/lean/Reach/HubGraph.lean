module
public import Reach.PointIndex

@[expose] public section

/-! Separate record addresses and auxiliary addresses. A shared auxiliary label represents all directed connections from its incoming set to its outgoing set. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}

abbrev Wiring := List (Nat × Nat) × List (Nat × Nat)

def slot (x : Nat) := pair 0 x
def mid (i : Nat) := pair 1 i
def graph (W : Wiring) : Wave.Arcs :=
  W.1.map (fun p => (slot p.1,mid p.2)) ++ W.2.map (fun p => (mid p.2,slot p.1))

def link (W : Wiring) (x y : Nat) :=
  ∃ i, (x,i) ∈ W.1 ∧ (y,i) ∈ W.2

variable {W T : Wiring}

theorem slot_inj (h : slot x = slot y) : x=y := (pair_inj h).2

theorem mid_inj (h : mid x = mid y) : x=y := (pair_inj h).2

theorem separate (x y : Nat) : slot x ≠ mid y := fun h => Nat.zero_ne_one (pair_inj h).1

theorem link_path (p : link W x y) : Path (Wave.arc (graph W)) (slot x) (slot y) := by
  obtain ⟨i,s,t⟩ := p
  have a : Wave.arc (graph W) (slot x) (mid i) := List.mem_append_left _ (List.mem_map_of_mem s)
  exact (Path.edge a).step (List.mem_append_right _ (List.mem_map_of_mem t))

theorem link_trace (p : Path (Wave.arc (graph W)) (slot x) z) :
    (∃ y, z = slot y ∧ Path (link W) x y) ∨
    ∃ y i, z = mid i ∧ Path (link W) x y ∧ (y,i) ∈ W.1 := by
  induction p with
  | nil => exact .inl ⟨x,rfl,.nil⟩
  | @step u v _ a ih =>
    rcases List.mem_append.mp a with m|m
    · obtain ⟨⟨y,i⟩,q,b⟩ := List.mem_map.mp m
      have d : slot y = u := congrArg Prod.fst b
      have e : mid i = v := congrArg Prod.snd b
      rcases ih with ⟨t,f,p⟩|⟨_,_,g,_⟩
      · have k := slot_inj (d.trans f)
        subst t; exact .inr ⟨_,_,e.symm,p,q⟩
      exact False.elim (separate _ _ (d.trans g))
    obtain ⟨⟨y,i⟩,q,b⟩ := List.mem_map.mp m
    have d : mid i = u := congrArg Prod.fst b
    have e : slot y = v := congrArg Prod.snd b
    rcases ih with ⟨t,f,_⟩|⟨z,j,g,p,r⟩
    · exact False.elim (separate _ _ (d.trans f).symm)
    have k := mid_inj (d.trans g)
    subst j; exact .inl ⟨_,e.symm,p.step ⟨_,r,q⟩⟩

theorem link_walk (W : Wiring) (x y : Nat) :
    Path (Wave.arc (graph W)) (slot x) (slot y) ↔ Path (link W) x y := by
  constructor
  · intro h
    rcases link_trace h with ⟨z,e,t⟩|⟨_,_,e,_⟩
    · rwa [slot_inj e]
    exact False.elim (separate _ _ e)
  intro h
  induction h with
  | nil => exact .nil
  | step _ e ih => exact ih.trans (link_path e)

def tag (i : Nat) (p : Nat × Nat) := (p.1,pair i p.2)

def plus (W T : Wiring) : Wiring :=
  (W.1.map (tag 0) ++ T.1.map (tag 1),W.2.map (tag 0) ++ T.2.map (tag 1))

def reverse (W : Wiring) : Wiring := (W.2,W.1)

theorem tag_mem {L : List (Nat × Nat)} : (x,i) ∈ L.map (tag j) ↔ ∃ u, (x,u) ∈ L ∧ pair j u=i := by
  simp [tag]; grind

theorem link_plus (W T : Wiring) : link (plus W T) x y ↔ link W x y ∨ link T x y := by
  simp only [link,plus,List.mem_append,tag_mem]
  constructor
  · rintro ⟨_,(⟨i,p,rfl⟩|⟨i,p,rfl⟩),(⟨j,q,h⟩|⟨j,q,h⟩)⟩ <;> rw [pair_iff] at h <;> grind
  rintro (⟨i,p,q⟩|⟨i,p,q⟩)
  · exact ⟨pair 0 i,.inl ⟨_,p,rfl⟩,.inl ⟨_,q,rfl⟩⟩
  exact ⟨pair 1 i,.inr ⟨_,p,rfl⟩,.inr ⟨_,q,rfl⟩⟩

theorem link_reverse (W : Wiring) : link (reverse W) x y ↔ link W y x := by
  simp [link,reverse,and_comm]

def volume (W : Wiring) := W.1.length + W.2.length

theorem size (W : Wiring) : (graph W).length = volume W := by simp [graph,volume]
theorem sum (W T : Wiring) : volume (plus W T) = volume W + volume T := by
  simp [plus,volume]; omega

end Reach.Hub
