module
public import Reach.Marked

@[expose] public section

/-! Logical layouts before subdivision. A partition has nonempty
leaves and disjoint children covering their parent. -/
namespace Reach.Tape.Layout
open Flux
variable {a : Signal Nat} {c : Bool → Layout} {l m k : Layout} {i : Bool}

def maps (u : Signal Nat → Signal Nat) : Layout → Layout
  | .leaf a => .leaf (u a)
  | .fork a c => .fork (u a) (fun i => maps u (c i))

theorem maps_area (u : Signal Nat → Signal Nat) (l : Layout) :
    (l.maps u).area = u l.area := by cases l <;> rfl
theorem maps_height (u : Signal Nat → Signal Nat) (l : Layout) :
    (l.maps u).height = l.height := by
  induction l with
  | leaf => rfl
  | fork _ _ ih => rw [maps,height,height,ih,ih]

def branchOf (x : Layout) : Layout → Prop
  | .leaf a => x = .leaf a
  | .fork a c => x = .fork a c ∨ ∃ i, branchOf x (c i)

def archive (l : Layout) : Cache := fun k _ => k.branchOf l

theorem stored : cached l.archive k ↔ k.branchOf l := ⟨fun ⟨_,v⟩ => v,fun v => ⟨[],v⟩⟩

theorem top (l : Layout) : l.branchOf l := by cases l <;> simp [branchOf]

theorem step (h : m.branchOf (c i)) : m.branchOf (.fork a c) := by
  rw [branchOf]; exact .inr ⟨_,h⟩

theorem nested (h : m.branchOf l) (g : k.branchOf m) : k.branchOf l := by
  induction l with
  | leaf => rw [branchOf] at h; rwa [← h]
  | fork _ _ ih =>
    rw [branchOf] at h
    rcases h with rfl|⟨i,r⟩
    · exact g
    exact step (ih i r)

theorem branchOf_maps (u : Signal Nat → Signal Nat) (h : k.branchOf l) :
    (k.maps u).branchOf (l.maps u) := by
  induction l with
  | leaf => rw [branchOf] at h; rw [h]; exact top _
  | fork _ _ ih =>
    rw [branchOf] at h
    rcases h with rfl|⟨i,f⟩
    · exact top _
    exact step (ih i f)

structure Split (a : Signal Nat) (c : Bool → Layout) : Prop where
  all : ∀ x, a x = true ↔ ∃ i, (c i).area x = true
  apart : ∀ i j x, (c i).area x = true → (c j).area x = true → i = j

def Partition : Layout → Prop
  | .leaf a => ∃ x, a x = true
  | .fork a c => Split a c ∧ ∀ i, (c i).Partition

theorem Split.sub (s : Split a c) (i : Bool) : inside (c i).area a :=
  fun x h => (s.all x).mpr ⟨i,h⟩

theorem Partition.present (z : l.Partition) : ∃ x, l.area x = true := by
  induction l with
  | leaf => exact z
  | fork _ _ ih =>
    obtain ⟨x,h⟩ := ih false (z.2 false)
    exact ⟨_,z.1.sub false _ h⟩

theorem Partition.inherits (z : l.Partition) (g : k.branchOf l) :
    k.Partition ∧ inside k.area l.area := by
  induction l with
  | leaf => rw [branchOf] at g; rw [g]; exact ⟨z,fun _ h => h⟩
  | fork _ _ ih =>
    rw [branchOf] at g
    rcases g with rfl|⟨i,h⟩
    · exact ⟨z,fun _ h => h⟩
    obtain ⟨v,m⟩ := ih i (z.2 i) h
    exact ⟨v,fun x e => z.1.sub i _ (m _ e)⟩

theorem Partition.domains (z : l.Partition) : Tape.domains l.archive l.area := by
  intro k m
  have u := z.inherits (stored.mp m)
  exact ⟨u.2,u.1.present⟩

theorem Partition.strict (z : Partition (.fork a c)) (h : k.branchOf (c i)) : a ≠ k.area := by
  obtain ⟨x,t⟩ := (z.2 (!i)).present
  intro eq
  have m := z.1.sub _ x t
  rw [eq] at m
  have := z.1.apart _ _ x t (((z.2 i).inherits h).2 _ m)
  cases i <;> contradiction

theorem Partition.consistent (z : l.Partition) : Consistent l.archive := by
  constructor
  · intro k m h g e
    rw [stored] at h g
    induction l with
    | leaf => rw [branchOf] at h g; exact h.trans g.symm
    | fork _ _ ih =>
      rw [branchOf] at h g
      rcases h with rfl|⟨i,h⟩ <;> rcases g with rfl|⟨j,g⟩
      · rfl
      · exact (z.strict g e).elim
      · exact (z.strict h e.symm).elim
      · obtain ⟨v,m⟩ := (z.2 i).inherits h
        obtain ⟨x,y⟩ := v.present
        have o := m x y
        rw [e] at y
        obtain rfl := z.1.apart i j _ o (((z.2 j).inherits g).2 _ y)
        exact ih i (z.2 i) h g
  · intro a c m i
    exact stored.mpr (nested (stored.mp m) (step (i := i) (top _)))

end Reach.Tape.Layout
