module
public import Reach.DisjointCosts

@[expose] public section

/-! At most three reverse columns at a recursion leaf. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def single (l : List Arc) (pos : Nat → Nat) (v : List Nat) (i : Nat) : Block :=
  let f := (backward l (allAt pos [i])).owner
  ⟨[i],i,save v (fun x => if (f (pos x)).isSome then some (0,0) else none)⟩

theorem single_ok (g : Agrees H pos v l) (m : i ∈ v) (x : Nat) :
    ((single l pos v i).row x = some (0,0) ↔ x ∈ v ∧ Path H (pos x) (pos i)) ∧
    ((single l pos v i).row x = none ∨ (single l pos v i).row x = some (0,0)) := by
  have j := appears (y:=pos x) (retrieve l (startsAt pos [i])).2
  simp only [region,List.mem_singleton,exists_eq_left,inverse ] at j
  by_cases h : x ∈ v
  · have t : ((backward l (allAt pos [i])).owner (pos x)).isSome = true ↔
        Path H (pos x) (pos i) := j.trans (g _ _ h m)
    simp only [single,save_eq,h,ite_true,t,true_and]; split <;> simp_all
  simp [single,save_eq,h]

def base (l : List Arc) (pos : Nat → Nat) (v : List Nat) :=
  v.map (single l pos v)

theorem single_volume (l pos v) (w : List Nat) :
    volume (w.map (single l pos v)) = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [volume,List.map_cons,single,List.sum_cons,List.length_nil,List.length_cons] at *
    omega

theorem tiny (g : Agrees H pos v l) (q : Ordered n v) (small : v.length < 4) :
    Represents n H pos v (base l pos v) := by
  constructor
  · intro b t
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
    refine ⟨⟨?_,by simp [single]⟩,by simpa [single] using m,?_⟩
    · intro x s; obtain rfl := List.mem_singleton.mp s; exact q.valid _ m
    intro x h
    by_cases z : x ∈ v
    · exact z
    simp [single,save_eq,z] at h
  · rw [base,single_volume]; omega
  · intro x
    apply Nat.le_trans List.countP_le_length
    simp only [base,List.length_map,rows]; omega
  intro x y
  constructor
  · rintro ⟨b,t,h,z⟩
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨k,u⟩ := single_ok g m x
    rcases u with e|e
    · rw [e] at z; contradiction
    exact ⟨(k.mp e).1,m,(k.mp e).2⟩
  rintro ⟨m,t,b⟩
  refine ⟨_,List.mem_map.mpr ⟨y,t,rfl⟩,List.mem_singleton.mpr rfl,?_⟩
  rw [(single_ok g t x).1.mpr ⟨m,b⟩]
  simp [single,contains,offset]

end Reach.Brush
