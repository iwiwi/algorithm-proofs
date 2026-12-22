module
public import Reach.MarkedRows

@[expose] public section

/-! Two traversals suffice to keep exactly those private vertices
and arcs which might occur on a terminal-to-terminal path. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def allAt (pos : Nat → Nat) (v : List Nat) :=
  v.map (fun x => (0,pos x))

def region (pos : Nat → Nat) (v : List Nat) (y : Nat) :=
  ∃ x, x ∈ v ∧ y = pos x

theorem startsAt (pos v) : ordered (allAt pos v) := by
  unfold ordered allAt
  rw [List.pairwise_map]
  exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _)

theorem appears {f : Nat → Option Nat} (t : First H (allAt pos v) f) :
    (f y).isSome = true ↔ ∃ x, region pos v x ∧ Path H x y := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨i,z⟩
    obtain ⟨x,u,r⟩ := t.1 _ _ z
    obtain ⟨j,a,h⟩ := List.mem_map.mp u
    exact ⟨x,⟨_,a,(Prod.mk.inj h).2.symm⟩,r⟩
  rintro ⟨_,⟨x,m,rfl⟩,r⟩
  obtain ⟨j,_,e⟩ := t.2 _ 0 ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,r⟩
  exact ⟨j,e⟩

def keep (l : List Arc) (pos : Nat → Nat) (v : List Nat) : Nat → Bool :=
  let A := allAt pos v
  let F := (forward l A).owner
  let B := (backward l A).owner
  fun x => (F x).isSome && (B x).isSome

theorem kept_iff :
    keep l pos v x = true ↔ live (present l) (region pos v) x := by
  simp only [keep,Bool.and_eq_true,appears (propagate l (startsAt pos v)).2,
    appears (retrieve l (startsAt pos v)).2]
  exact ⟨fun ⟨⟨i,h,a⟩,j,t,z⟩ => ⟨i,j,h,t,a,turn z⟩,
    fun ⟨i,j,h,t,a,z⟩ => ⟨⟨i,h,a⟩,j,t,turn z⟩⟩

def eligible (mark : Nat → Bool) (e : Arc) := mark e.1 && mark e.2.1

def restrictTo (l : List Arc) (pos : Nat → Nat) (v : List Nat) :=
  l.filter (eligible (keep l pos v))

theorem restrict_eq (l pos v) :
    present (restrictTo l pos v) = trim (present l) (region pos v) := by
  funext i j; apply propext
  rw [trim,present,Sparse.proj]
  unfold present
  rw [Sparse.proj]
  simp only [restrictTo,List.mem_filter,eligible,Bool.and_eq_true,kept_iff]
  exact ⟨fun ⟨_,a,b,c⟩ => ⟨⟨_,a⟩,b,c⟩,fun ⟨⟨_,a⟩,b,c⟩ => ⟨_,a,b,c⟩⟩

theorem Agrees.restrict (g : Agrees H pos v l) (w' : w ⊆ v) :
    Agrees H pos w (restrictTo l pos w) := by
  intro i j t u
  rw [restrict_eq,trim_iff (show region pos w (pos i) from ⟨_,t,rfl⟩)
    (show region pos w (pos j) from ⟨_,u,rfl⟩)]
  exact g _ _ (w' t) (w' u)

end Reach.Brush
