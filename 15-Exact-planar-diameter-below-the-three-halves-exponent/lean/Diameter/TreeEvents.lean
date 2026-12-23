module

public import Diameter.CoRecords
public import Diameter.PlanarIndex

@[expose] public section

namespace Diameter.Trees

open Planar.QCircuit Cluster Climb TimeLine Polygon

abbrev Parents (V D : Type) := List (Span (V × D))

variable {V D F : Type} {A : Layout V D} {t : A.Tree}
  {jobs : Parents V D} {i : Nat} {d : D}

def Scheduled (t : A.Tree) (jobs : Parents V D) (i : Nat) :=
  ∀ x d, (x,d) ∈ now i jobs ↔ x ≠ t.root ∧ t.pick x = d

def simple (A : Layout V D) (jobs : Parents V D) : List (Span (Link V)) :=
  jobs.map (fun p => ⟨p.start,p.stop,(p.data.1,A.End p.data.2)⟩)

def exclude (rev : D → D) (jobs : Parents V D) : List (Span D) :=
  jobs.flatMap (fun s =>
    [⟨s.start,s.stop,s.data.2⟩,⟨s.start,s.stop,rev s.data.2⟩])

theorem exclude_length (rev : D → D) (jobs : Parents V D) :
    (exclude rev jobs).length = 2*jobs.length := by
  induction jobs with
  | nil => rfl
  | cons x xs ih =>
    simp only [exclude,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem visible_simple (A : Layout V D) (jobs : Parents V D) (i : Nat) :
    now i (simple A jobs) = (now i jobs).map (fun e => (e.1,A.End e.2)) := by
  induction jobs with
  | nil => rfl
  | cons x xs ih =>
    rw [show simple A (x::xs) = ⟨x.start,x.stop,(x.data.1,A.End x.data.2)⟩::simple A xs
      from rfl,now_cons,now_cons,ih]
    split <;> rfl

theorem visible_exclude (rev : D → D) (jobs : Parents V D) (i : Nat) :
    now i (exclude rev jobs) = (now i jobs).flatMap (fun e => [e.2,rev e.2]) := by
  induction jobs with
  | nil => rfl
  | cons x xs ih =>
    rw [show exclude rev (x::xs) =
      ⟨x.start,x.stop,x.data.2⟩::⟨x.start,x.stop,rev x.data.2⟩::exclude rev xs from rfl,
      now_cons,now_cons,now_cons,ih]
    simp only
    split <;> rfl

theorem Scheduled.complete (p : Scheduled t jobs i) : Complete t (now i (simple A jobs)) := by
  rw [visible_simple]
  constructor
  · intro x y m
    obtain ⟨⟨a,b⟩,hit,eq⟩ := List.mem_map.mp m
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    dsimp only at e f
    subst a y
    obtain ⟨ne,step⟩ := (p x b).mp hit
    exact ⟨ne,congrArg A.End step⟩
  intro x ne
  exact ⟨_,List.mem_map.mpr ⟨(x,t.pick x),(p _ _).mpr ⟨ne,rfl⟩,rfl⟩⟩

theorem Scheduled.mem (p : Scheduled t jobs i) : d ∈ now i (exclude A.rev jobs) ↔ t.on d := by
  rw [visible_exclude,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,e⟩,hit,g⟩
    obtain ⟨ne,rfl⟩ := (p _ _).mp hit
    rcases List.mem_cons.mp g with rfl|r
    · exact .inl (t.up_pick ne)
    obtain rfl := List.mem_singleton.mp r
    exact (t.sym _).mp (.inl (t.up_pick ne))
  intro h
  rcases h with u|u
  · exact ⟨(_,d),(p _ _).mpr u,.head _⟩
  exact ⟨(_,A.rev d),(p _ _).mpr u,List.mem_cons.mpr (.inr (List.mem_singleton.mpr
    (t.dual _).symm))⟩

theorem depth_bound (t : A.Tree) {n} (I : Index V n) (x : V) : t.depth x < n := by
  have path (x : V) : ∃ xs : List V, xs.Nodup ∧ xs.length = t.depth x + 1 ∧
      ∀ y ∈ xs, t.Under y x := by
    induction x using WellFounded.induction (measure t.depth).wf with
    | h x path =>
    by_cases eq : x = t.root
    · subst x
      exact ⟨[t.root],by simp,by simp [t.zero],by
        intro y m; rw [List.mem_singleton.mp m]; exact .self⟩
    obtain ⟨xs,u,s,q⟩ := path (t.parent x) (t.less eq)
    refine ⟨x::xs,List.nodup_cons.mpr ⟨fun m => t.parent_ne eq (q _ m),u⟩,?_,?_⟩
    · rw [List.length_cons,s,t.rise x eq]
      rfl
    intro y m
    rcases List.mem_cons.mp m with rfl|p
    · exact .self
    exact .child x eq (q _ p)
  obtain ⟨xs,u,h,_⟩ := path x
  have := u.length_le_of_subset (show xs ⊆ I.list from fun _ _ => I.all _)
  rw [I.length,h] at this
  exact this

end Diameter.Trees
