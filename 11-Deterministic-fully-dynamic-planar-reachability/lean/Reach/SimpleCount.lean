module
public import Reach.PortMap

@[expose] public section

/-! In a connected simple map with more than one face, start at
an edge leaving the given dual vertex. Its first three darts in the
face walk are different. -/
namespace Reach.Ports
open Flux Tape
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {x : Dart E} {L : List E} {a b : F}

structure Simple (p : Ends V E) : Prop where
  proper : ∀ x, site p x ≠ site p (twin x)
  distinct : ∀ x y, site p x = site p y → site p (twin x) = site p (twin y) → x = y

theorem leave_face (full : Full d L) (h : b ≠ a) :
    ∃ x, site d x = a ∧ site d (twin x) ≠ a := by
  obtain ⟨_,_,_,_,k,rfl,e⟩ := leave (S := fun x => x = a) rfl h (full a b)
  obtain ⟨x,_,u,v⟩ := as_slot k
  exact ⟨x,u,fun g => e (v.symm.trans g)⟩

theorem no_mono (s : Simple p) (o : Orders p d r) (x : Dart E) : x ≠ spin r ones x := by
  intro e
  exact s.proper x ((congrArg (site p) e).trans (o.tail (twin x)))

theorem step_face (o : Orders p d r) (x : Dart E) :
    site d (spin r ones x) = site d x := by
  change site d (r (twin x)) = _
  rw [o.face,twin_twin]

theorem no_pair (s : Simple p) (o : Orders p d r) (x : Dart E)
    (neq : site d (twin x) ≠ site d x) : x ≠ spin r ones (spin r ones x) := by
  intro e
  let y := spin r ones x
  have a : site p x = site p (twin y) := (congrArg (site p) e).trans (o.tail (twin y))
  have b : site p (twin x) = site p (twin (twin y)) :=
    (o.tail (twin x)).symm.trans (congrArg (site p) (twin_twin y).symm)
  have eq := s.distinct x (twin y) a b
  exact neq ((congrArg (site d ∘ twin) eq).trans
    ((congrArg (site d) (twin_twin y)).trans (step_face o x)))

theorem three (s : Simple p) (o : Orders p d r) (full : Full d L) (h : b ≠ a) :
    ∃ l : List (Dart E), l.length = 3 ∧ l.Nodup ∧ ∀ x, x ∈ l → site d x = a := by
  obtain ⟨x,rfl,neq⟩ := leave_face full h
  refine ⟨[x,spin r ones x,spin r ones (spin r ones x)],rfl,?_,?_⟩
  · simp [no_mono s o,no_pair s o x neq]
  · simp [step_face o]

theorem distinct_count {X Y : Type} {A : List X} {f : Y → X} {k : X → List Y}
    {n : Nat} (nd : A.Nodup)
    (g : ∀ a, (k a).length = n ∧ (k a).Nodup ∧ ∀ y, y ∈ k a → f y = a) :
    (A.flatMap k).length = n*A.length ∧ (A.flatMap k).Nodup := by
  induction A with
  | nil => simp
  | cons x a ih =>
    obtain ⟨u,w⟩ := List.nodup_cons.mp nd
    obtain ⟨l,z⟩ := ih w
    rw [List.flatMap_cons,List.length_append,List.length_cons,l,(g x).1,Nat.mul_succ]
    refine ⟨Nat.add_comm _ _,List.nodup_append.mpr ⟨(g x).2.1,z,?_⟩⟩
    rintro y m _ h rfl
    obtain ⟨b,r,t⟩ := List.mem_flatMap.mp h
    exact u (((g b).2.2 _ t).symm.trans ((g x).2.2 _ m) ▸ r)

theorem many_faces (s : Simple p) (o : Orders p d r) (full : Full d L) (all : ∀ e, e ∈ L)
    {W : List F} (w : Universe W) (h : b ≠ a) : 3*W.length ≤ 2*L.length := by
  classical
  have atLeast (v : F) : ∃ l : List (Dart E),
      l.length = 3 ∧ l.Nodup ∧ ∀ x, x ∈ l → site d x = v := by
    by_cases t : a = v
    · subst v; exact three s o full h
    exact three s o full t
  let k := fun v => Classical.choose (atLeast v)
  obtain ⟨l,nd⟩ := distinct_count (k := k) (f := site d) (n := 3)
    w.unique (fun v => Classical.choose_spec (atLeast v))
  rw [← all_length,← l]
  exact Same.smaller nd (fun x _ => all_slots all x)

theorem planar_size [DecidableEq V] [DecidableEq F] {U : List V} {W : List F}
    (s : Simple p) (o : Orders p d r) (map : Sphere p d L U W) (all : ∀ e, e ∈ L) :
    L.length ≤ 3*U.length := by
  have h := map.euler
  obtain ⟨v,m⟩ := map.faces.root
  by_cases t : ∃ w, w ≠ v
  · obtain ⟨w,k⟩ := t
    have := many_faces s o map.dualConnected all map.faces k
    omega
  have z : W.length ≤ [v].length :=
    Same.smaller map.faces.unique
      (fun w _ => List.mem_singleton.mpr (Classical.byContradiction (fun u => t ⟨_,u⟩)))
  simp at z; omega

end Reach.Ports
