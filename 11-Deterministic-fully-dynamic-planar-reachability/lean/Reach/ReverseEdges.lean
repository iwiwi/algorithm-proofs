module
public import Reach.PortIndex

@[expose] public section

/-! Independent orientation choices for the names of support
edges. Changing the storage orientation does not change the physical
rotation system or either permitted direction. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {x : Dart E} {L : List E} {U : List V} {W : List F}

def rev (P : Ends V E) (b : Signal E) : Ends V E :=
  fun e => if b e then (P e).swap else P e
def remap (b : Signal E) (x : Dart E) : Dart E := (x.1,x.2 ^^ b x.1)
def reord (r : Dart E → Dart E) (b : Signal E) := remap b ∘ r ∘ remap b
def flags (s : Signal (Dart E)) (b : Signal E) := s ∘ remap b

variable (b : Signal E)

theorem again (x : Dart E) : remap b (remap b x) = x := by simp [remap]
theorem flip (x : Dart E) : remap b (twin x) = twin (remap b x) := by
  rcases x with ⟨a,z⟩; cases z <;> cases e : b a <;> simp [remap,twin,e]
theorem same (p : Ends V E) (x : Dart E) : site (rev p b) x = site p (remap b x) := by
  rcases x with ⟨a,z⟩; cases z <;> cases e : b a <;> simp [rev,site,remap,e]
theorem retag (p : Ends V E) (x : Dart E) : site (rev p b) (remap b x) = site p x := by
  rw [same,again]

theorem reorient (o : Orders p d r) : Orders (rev p b) (rev d b) (reord r b) := by
  have i : Inject (remap b) := by
    intro x y h
    exact (again b x).symm.trans ((congrArg (remap b) h).trans (again b y))
  refine ⟨fun h => i (o.perm (i h)),?_,?_,?_⟩
  · intro a; simp [reord,o.tail,same,again]
  · intro a; simp [reord,same,again,o.face,flip]
  intro x y h
  rw [same,same] at h
  have k (x y : Dart E) (g : Step r x y) :
      Path (Step (reord r b)) (remap b x) (remap b y) := by
    apply Path.edge
    simp [Step,reord,again,show r x = y from g]
  have a := (o.runs _ _ h).map (remap b) k
  rwa [again,again] at a

theorem directed (p : Ends V E) (s : Signal (Dart E)) :
    graphOf (rev p b) (flags s b) = graphOf p s := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,t,rfl,rfl⟩
    rw [same,same,flip]
    exact ⟨_,t,rfl,rfl⟩
  rintro ⟨z,t,rfl,rfl⟩
  exact ⟨remap b z,by simp [flags,again,t],retag _ _ _,by rw [← flip,retag]⟩

theorem full (u : Full p L) : Full (rev p b) L := by
  intro x y
  apply (u x y).expand
  rintro _ _ ⟨e,m,h⟩
  refine .edge ⟨e,m,?_⟩
  cases z : b e <;> rcases h with t|t <;> simp [joins,rev,t,z]

theorem simple (q : Ports.Simple p) : Ports.Simple (rev p b) := by
  constructor
  · intro x; rw [same,same,flip]; exact q.proper _
  intro x y l h
  simp only [same,flip] at l h
  have e := q.distinct _ _ l h
  exact (again b x).symm.trans ((congrArg (remap b) e).trans (again b y))

theorem loopless (h : simpleEnds p) : simpleEnds (rev p b) := by
  intro e; cases z : b e <;> simp [rev,z,h e,Ne.symm (h e)]

theorem subcubic [DecidableEq V] (h : Cubic p L) : Cubic (rev p b) L := by
  intro v
  have eq : (star (rev p b) v L).length = (star p v L).length := by
    clear h
    induction L with
    | nil => rfl
    | cons e l ih =>
      cases u : b e <;> by_cases g : (p e).1 = v <;> by_cases t : (p e).2 = v <;>
        simp [star,rev,u,g,t] at ih ⊢ <;> omega
  exact eq ▸ h v

theorem sphere [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (o : Orders p d r) (s : Sphere p d L U W) (all : ∀ e, e ∈ L) :
    Sphere (rev p b) (rev d b) L U W :=
  (reorient b o).sphere s.vertices s.faces s.labels all (full b s.connected)
    (full b s.dualConnected) s.euler

end Reach.Naming
