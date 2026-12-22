module
public import Reach.Surface
public import Reach.Choose

@[expose] public section

/-! Allow the host of a finite Euler map to be embedded in a larger
carrier such as the integers used by the stored arc lists. -/
namespace Reach.Flux

variable {A V F E : Type}

def relabel (p : Ends V E) (i : V → A) : Ends A E :=
  fun e => (i (p e).1,i (p e).2)

def Inject (i : V → A) := ∀ {x y}, i x = i y → x = y

variable {p : Ends V E} {d : Ends F E} {i : V → A} {L : List E} {e : E} {x y : V}

theorem joins_map (h : joins p e x y) (i : V → A) : joins (relabel p i) e (i x) (i y) := by
  rcases h with h|h <;> simp [joins,relabel,h]

theorem meets_map (h : Inject i) :
    meets (relabel p i) e (i x) ↔ meets p e x := by
  simp only [meets,relabel]
  exact or_congr ⟨fun k => h k,congrArg i⟩ ⟨fun k => h k,congrArg i⟩

theorem Walk.map (path : Walk p x y L) (i : V → A) :
    Walk (relabel p i) (i x) (i y) L := by
  induction path with
  | nil => exact .nil _
  | step e _ ih => exact .step (joins_map e _) ih

theorem Tours_map [DecidableEq F] {q : F → List E} (t : Words.Tours p d L q)
    (i : V → A) : Words.Tours (relabel p i) d L q := by
  refine ⟨?_,t.edges⟩
  intro f
  obtain ⟨v,path⟩ := t.trace f
  exact ⟨_,path.map i⟩

variable [DecidableEq V] [DecidableEq A]

theorem star_map (h : Inject i) (x : V) :
    star (relabel p i) (i x) L = star p x L := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    have eq (a : V) : i a = i x ↔ a = x := ⟨fun v => h v,congrArg i⟩
    simp only [star,ih,relabel,eq]

theorem Order.map (h : Inject i) {C : Choices V E} (ord : Order p C) :
    ∃ D, Order (relabel p i) D ∧ names D = names C := by
  induction ord with
  | nil => exact ⟨_,.nil,rfl⟩
  | @cons e v l fresh hit miss _ ih =>
    obtain ⟨D,good,n⟩ := ih
    have eq (a : V) : i v = i a ↔ v = a := ⟨fun z => h z,congrArg i⟩
    have col : column (relabel p i) e (i v) = true := by
      simpa only [column,unit,plus,relabel,eq,decide_eq_true_eq] using hit
    refine ⟨(e,i v)::D,.cons (by rwa [n]) col ?_ good,by rw [names_cons,n]; rfl⟩
    intro a m k
    exact miss a (n ▸ m) ((meets_map h).mp k)

theorem Rotation.map [Nonempty F] (h : Inject i) (rot : Rotation p d L) :
    Rotation (relabel p i) d L := by
  intro y
  by_cases inside : ∃ x, i x = y
  · obtain ⟨x,rfl⟩ := inside
    rw [star_map h]
    exact rot x
  have empty : star (relabel p i) y L = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e m
    rcases ((star_mem _ _ _ _).mp m).2 with u|v
    · exact inside ⟨_,u.symm⟩
    · exact inside ⟨_,v.symm⟩
  -- A face is needed for the empty walk.
  exact ⟨Classical.choice (inferInstance : Nonempty F),[],.nil _,by rw [empty]⟩

variable [DecidableEq F]

theorem Plane.map [Nonempty F] (h : Inject i) (pl : Plane p d L) :
    Plane (relabel p i) d L := by
  obtain ⟨r,s,m,⟨C,ord,n⟩,dual⟩ := pl.split
  obtain ⟨D,good,eq⟩ := ord.map h
  exact ⟨pl.distinct,pl.rotation.map h,r,s,m,⟨D,good,eq.trans n⟩,dual⟩

theorem Sphere.map [DecidableEq E] {U : List V} {W : List F}
    (s : Sphere p d L U W) (h : Inject i) :
    Plane (relabel p i) d L := by
  obtain ⟨f,_⟩ := s.faces.root
  letI : Nonempty F := ⟨f⟩
  exact s.plane.map h

end Reach.Flux
