module
public import Reach.Circuits
public import Reach.Faces
public import Reach.Stamps

@[expose] public section

/-! A dart has a vertex, a directed side of its edge, and hence a left
face. On erasing an edge its incidence stays in the rotation as a mark,
with no physical step. -/
namespace Reach.Tape
open Flux Words
variable {E V F J : Type}
abbrev Dart (E : Type) := E × Bool

def site (p : Ends V E) (x : Dart E) := if x.2 then (p x.1).2 else (p x.1).1
def twin (x : Dart E) : Dart E := (x.1,!x.2)
def move (k : Signal E) (x : Dart E) := if k x.1 then twin x else x
def spin (r : Dart E → Dart E) (k : Signal E) (x : Dart E) := r (move k x)
def allDarts (L : List E) := L.flatMap fun e => [(e,false),(e,true)]
def marks (k : Signal E) (w : List (Dart E)) := w.filter (fun x => !(k x.1))
def read (k : Signal E) (w : List (Dart E)) :=
  (w.filter (fun x => k x.1)).map Prod.fst

structure Orders (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E) : Prop where
  perm : Inject r
  tail : ∀ x, site p (r x) = site p x
  face : ∀ x, site d (r x) = site d (twin x)
  runs : ∀ x y, site p x = site p y → Path (Step r) x y

variable {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {k : Signal E} {i : F → J} {x y : Dart E}
    {w : List (Dart E)} {L : List E}

theorem all_slots (l : ∀ e, e ∈ L) (x : Dart E) : x ∈ allDarts L := by
  obtain ⟨e,b⟩ := x
  exact List.mem_flatMap.mpr ⟨e,l e,by cases b <;> simp⟩

theorem twin_twin (x : Dart E) : twin (twin x) = x := by simp [twin]
theorem twin_inc (x : Dart E) : (twin x).1 = x.1 := rfl

theorem move_move (k : Signal E) (x : Dart E) : move k (move k x) = x := by
  cases e : k x.1 <;> simp [move,e,twin_inc,twin_twin]

theorem spin_inj (o : Orders p d r) (k : Signal E) : Inject (spin r k) := by
  intro a b h
  exact (move_move k a).symm.trans
    ((congrArg (move k) (o.perm h)).trans (move_move k b))

theorem ends (p : Ends V E) (x : Dart E) :
    joins p x.1 (site p x) (site p (twin x)) := by
  obtain ⟨a,b⟩ := x
  cases b <;> simp [joins,site,twin]

theorem as_slot {a b : V} {e : E} (h : joins p e a b) :
    ∃ x : Dart E, x.1 = e ∧ site p x = a ∧ site p (twin x) = b := by
  rcases h with h|h
  · exact ⟨(e,false),rfl,by simp [site,h],by simp [site,twin,h]⟩
  · exact ⟨(e,true),rfl,by simp [site,h],by simp [site,twin,h]⟩

theorem relabeled (p : Ends V E) (x : Dart E) (j : V → J) :
    site (relabel p j) x = j (site p x) := by
  simp [site,relabel]; split <;> simp

theorem stays (o : Orders p d r) (off : k x.1 = false) :
    site p (spin r k x) = site p x := by simp [spin,move,off,o.tail]

theorem goes (o : Orders p d r) (on : k x.1 = true) :
    joins p x.1 (site p x) (site p (spin r k x)) := by
  simpa [spin,move,on,o.tail] using ends p x

theorem face_stays (o : Orders p d r) (cl : Collapse d L k i)
    (l : ∀ e, e ∈ L) (x : Dart E) :
    site (relabel d i) (spin r k x) = site (relabel d i) x := by
  rw [relabeled,relabeled,spin,o.face]
  cases on : k x.1
  · rw [move,ite_eq_right (by simp [on])]
    obtain ⟨a,b⟩ := x
    cases b <;> simp [site,twin,cl.along _ (l a) on]
  · simp [move,on,twin_twin]

theorem face_path (o : Orders p d r) (cl : Collapse d L k i)
    (l : ∀ e, e ∈ L) (a : Path (Step (spin r k)) x y) :
    site (relabel d i) x = site (relabel d i) y := by
  induction a with
  | nil => rfl
  | step _ h ih => exact ih.trans ((face_stays o cl l _).symm.trans (congrArg _ h))

theorem walking (o : Orders p d r) (h : Line (spin r k) x y w) :
    Walk p (site p x) (site p y) (read k w) := by
  induction h with
  | stop => exact .nil _
  | @go a b l _ ih =>
    cases t : k a.1
    · rw [stays o t] at ih
      simpa [read,t] using ih
    · simpa [read,t] using Walk.step (goes o t) ih

theorem member_read {e : E} (t : e ∈ read k w) :
    k e = true ∧ ∃ a, (e,a) ∈ w := by
  obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp t
  exact ⟨(List.mem_filter.mp m).2,b,(List.mem_filter.mp m).1⟩

theorem count_read [DecidableEq E] (e : E) (k : Signal E) (w : List (Dart E)) :
    (read k w).count e =
      if k e then w.count (e,false) + w.count (e,true) else 0 := by
  induction w with
  | nil => simp [read]
  | cons a l ih =>
    obtain ⟨f,b⟩ := a
    by_cases eq : f = e
    · subst f
      cases b <;> cases bit : k e <;> simp [read,bit] at ih ⊢ <;> omega
    · cases b <;> cases bit : k f <;> simp [read,bit,eq] at ih ⊢ <;> omega

end Reach.Tape
