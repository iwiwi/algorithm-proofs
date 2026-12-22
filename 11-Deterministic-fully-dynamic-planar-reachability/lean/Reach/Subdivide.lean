module
public import Reach.Shape

@[expose] public section

/-! Subdivide every edge twice. The ends adjacent to the original
vertices point out. The middle edge follows the old orientation. -/
namespace Reach.Thirds
open Flux Tape
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}

abbrev Point (V E : Type) := V ⊕ Dart E
abbrev Rail (E : Type) := Dart E ⊕ E

def owner (p : Ends V E) : Point V E → V
  | .inl v => v
  | .inr x => site p x

def ends (p : Ends V E) : Ends (Point V E) (Rail E)
  | .inl x => (.inl (site p x),.inr x)
  | .inr e => (.inr (e,false),.inr (e,true))

def side (d : Ends F E) : Ends F (Rail E)
  | .inl x => (site d x,site d (twin x))
  | .inr e => d e

def segment (e : E) : List (Rail E) := [.inl (e,false),.inr e,.inl (e,true)]
def rails (L : List E) := L.flatMap segment
def points (U : List V) (L : List E) : List (Point V E) :=
  U.map Sum.inl ++ (allDarts L).map Sum.inr

def origin : Rail E → E
  | .inl x => x.1
  | .inr e => e

theorem segment_in (z : Rail E) (e : E) : z ∈ segment e ↔ origin z = e := by
  rcases z with ⟨a,b⟩|a
  · cases b <;> simp [segment,origin]
  · simp [segment,origin]

theorem rails_in (z : Rail E) (L : List E) : z ∈ rails L ↔ origin z ∈ L := by
  simp [rails,segment_in]

theorem rails_all (all : ∀ e, e ∈ L) (z : Rail E) : z ∈ rails L := (rails_in _ _).mpr (all _)

theorem rails_size (L : List E) : (rails L).length = 3*L.length := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    change (segment e ++ rails l).length = _
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]; rfl

theorem points_size (U : List V) (L : List E) :
    (points U L).length = U.length + 2*L.length := by simp [points,all_length]

theorem rails_unique (nd : L.Nodup) : (rails L).Nodup := by
  induction L with
  | nil => simp [rails]
  | cons e l ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp nd
    change (segment e ++ rails l).Nodup
    refine List.nodup_append.mpr ⟨by simp [segment],ih t,?_⟩
    rintro x u _ m rfl
    exact ne ((segment_in _ _).mp u ▸ (rails_in _ _).mp m)

theorem darts_in (x : Dart E) (l : List E) : x ∈ allDarts l ↔ x.1 ∈ l := by
  rcases x with ⟨a,b⟩
  cases b <;> simp [allDarts]

theorem darts_unique (nd : L.Nodup) : (allDarts L).Nodup := by
  induction L with
  | nil => simp [allDarts]
  | cons e l ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp nd
    change ((e,false)::(e,true)::allDarts l).Nodup
    simp [ih t,darts_in,ne]

theorem points_all {U : List V} (u : Universe U) (nd : L.Nodup) (all : ∀ e, e ∈ L) :
    Universe (points U L) := by
  have cover (x) : x ∈ points U L := by
    cases x
    · simp [points,u.all]
    · simp [points,darts_in,all]
  obtain ⟨v,_⟩ := u.root
  refine ⟨List.nodup_append.mpr ⟨?_,?_,?_⟩,cover,⟨_,cover (.inl v)⟩⟩
  · exact map_nd u.unique (fun _ _ _ _ h => Sum.inl.inj h)
  · exact map_nd (darts_unique nd) (fun _ _ _ _ h => Sum.inr.inj h)
  · intro x l y r
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
    exact fun h => nomatch h

end Reach.Thirds
