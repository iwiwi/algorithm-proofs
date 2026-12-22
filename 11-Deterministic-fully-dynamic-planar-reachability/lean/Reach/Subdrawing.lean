module
public import Reach.Survey

@[expose] public section

/-! Restriction from the ambient finite sphere, with an injective map
into the common natural-number label space. -/
namespace Reach.Tape
open Flux Words Boundary

variable {V F E X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {a : Signal V} {L : List E} {vs : List V} {fs : List F}
    {u : X → Dart E} {i : F → F} {j : V → Nat} {k : Signal E}

def induced (p : Ends V E) (L : List E) (a : Signal V) :=
  ∀ x y, a x = true → a y = true → Path (whole p (L.filter (internal p a))) x y

theorem Orders.rename (o : Orders p d r) (inj : Inject j) :
    Orders (relabel p j) d r := by
  refine ⟨o.perm,?_,o.face,?_⟩
  · intro x; rw [relabeled,relabeled,o.tail]
  · intro x y h
    rw [relabeled,relabeled] at h
    exact o.runs x y (inj h)

theorem Gates.rename {b : Signal Nat} (o : Gates p a k u)
    (tag : ∀ x, b (j x) = a x) :
    Gates (relabel p j) b k u := by
  refine ⟨o.inj,fun x => ?_⟩
  rw [o.labels,unglued,unglued,relabeled,tag]

theorem anchor_inj (inj : Inject j) (g : Inject (anchor p u)) :
    Inject (anchor (relabel p j) u) := by
  intro x y eq
  unfold anchor at eq
  rw [relabeled,relabeled] at eq
  exact g (inj eq)

theorem induced_ends (p : Ends V E) (a : Signal V) (x : Dart E)
    (m : internal p a x.1 = true) : a (site p x) = true := by
  obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp m
  simp [site]; split
  · exact t
  · exact l

theorem labels_exist (inj : Inject j) (a : Signal V) :
    ∃ b : Signal Nat, (∀ v, b (j v) = a v) ∧ (∀ x, b x = true → ∃ v, j v = x) := by
  classical
  refine ⟨fun x => decide (∃ v, j v = x ∧ a v = true),?_,?_⟩
  · intro v
    simp only
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨w,h,t⟩ => inj h ▸ t,fun h => ⟨v,rfl,h⟩⟩
  · intro x h
    obtain ⟨v,e,_⟩ := of_decide_eq_true h
    exact ⟨v,e⟩

theorem Region.rename [DecidableEq V] [DecidableEq F] {b : Signal Nat}
    (o : Region p d r i a k L) (inj : Inject j)
    (tag : ∀ x, b (j x) = a x) (back : ∀ x, b x = true → ∃ v, j v = x)
    (root : Nonempty F) :
    Region (relabel p j) d r i b k L := by
  letI := root
  obtain ⟨v,h⟩ := o.inhabit
  refine ⟨o.rot.rename inj,o.classify,o.distinct,o.plane.map inj,o.labels,
    ⟨j v,(tag v).trans h⟩,fun x m => ?_,?_⟩
  · rw [relabeled,tag]
    exact o.kept _ m
  intro x y l t
  obtain ⟨x,rfl⟩ := back _ l
  obtain ⟨y,rfl⟩ := back _ t
  rw [tag] at l t
  have q := o.connected _ _ l t
  clear l t
  induction q with
  | nil => exact .nil
  | step _ e ih =>
    obtain ⟨f,z,E⟩ := e
    exact ih.step ⟨f,z,joins_map E j⟩

theorem off_exit {x : Dart E} (m : unglued p a (internal p a) x) :
    cut p a x.1 := by
  obtain ⟨s,b⟩ := x
  unfold unglued at m
  unfold cut
  cases b <;> simp [site,internal] at m <;> grind

theorem tag_face (cl : Collapse d L k i) (x : Dart E) (m : x.1 ∈ L) (off : k x.1 = false) :
    site (relabel d i) x = faceOf d i x.1 := by
  obtain ⟨s,b⟩ := x
  cases b <;> simp [site,relabel,faceOf,cl.along _ m off]

variable [DecidableEq V] [DecidableEq F] [DecidableEq E]

theorem make_region (map : Sphere p d L vs fs) (o : Orders p d r)
    (all : ∀ e, e ∈ L) (cl : Collapse d L (internal p a) i)
    (non : ∃ x, a x = true) (paths : induced p L a) :
    Region p d r i a (internal p a) L :=
  ⟨o,cl,map.labels,map.plane.erase cl map.vertices map.faces,all,non,induced_ends p a,paths⟩

omit [DecidableEq E] in
theorem at_most (map : Sphere p d L vs fs) (all : ∀ e, e ∈ L)
    (cl : Collapse d L (internal p a) i) (pins : Gates p a (internal p a) u)
    {t : PredV E} (sub : ∀ e, t e → e ∈ L)
    (route : ∀ e, e ∈ L → Path (links p t) (p e).1 (p e).2)
    (small : Budget (fun e => t e ∧ cut p a e) 2) :
    Budget (imageOf (anchor (relabel d i) u)) 2 := by
  apply (face_bound map.around cl sub route small).sub (Nat.le_refl 2)
  rintro _ ⟨x,rfl⟩
  have m := pins.inside x
  exact ⟨_,all _,off_exit m,(tag_face cl (u x) (all _) m.2).symm⟩

theorem from_tree (map : Sphere p d L vs fs) (o : Orders p d r)
    (all : ∀ e, e ∈ L) (non : ∃ x, a x = true) (paths : induced p L a)
    (pins : Gates p a (internal p a) u) (uniq : Inject (anchor p u))
    {t : PredV E} (sub : ∀ e, t e → e ∈ L)
    (route : ∀ e, e ∈ L → Path (links p t) (p e).1 (p e).2)
    (small : Budget (fun e => t e ∧ cut p a e) 2) (inj : Inject j) :
    ∃ b : Signal Nat, (∀ x, b (j x) = a x) ∧ (∀ y, b y = true → ∃ x, j x = y) ∧
      Nonempty (Survey (relabel p j) d r L b (internal p a) u) := by
  obtain ⟨b,s,v⟩ := labels_exist inj a
  obtain ⟨i,cl⟩ := collapse d L (internal p a)
  obtain ⟨root,_⟩ := map.faces.root
  have O := (make_region map o all cl non paths).rename inj s v ⟨root⟩
  obtain ⟨z,_⟩ := survey O (pins.rename s) map.faces (anchor_inj inj uniq)
    (at_most map all cl pins sub route small)
  exact ⟨b,s,v,⟨z⟩⟩

end Reach.Tape
