module
public import Reach.SignedOnline

@[expose] public section

/-! Unlabeled undirected sphere maps suffice at initialization.
Components with no edge and all input loops may be omitted. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Model
variable {n : Nat} {X : Graph n}

structure Raw (n : Nat) : Type 1 where
  V : Type
  F : Type
  E : Type
  [eqV : DecidableEq V]
  [eqF : DecidableEq F]
  [eqE : DecidableEq E]
  p : Ends V E
  d : Ends F E
  r : Dart E → Dart E
  order : Orders p d r
  U : List V
  W : List F
  L : List E
  sphere : Sphere p d L U W
  simple : Simple p
  all : ∀ e, e ∈ L
  edge : Nonempty E
  label : V → Fin n
  inject : Inject label

attribute [instance] Raw.eqV Raw.eqF Raw.eqE

def Raw.names (a : Raw n) := a.U.map a.label
def Raw.arc (a : Raw n) (x y : Fin n) :=
  ∃ z, a.label (site a.p z) = x ∧ a.label (site a.p (twin z)) = y

def Surface (X : Graph n) :=
  ∃ l : List (Raw n), (l.flatMap Raw.names).Nodup ∧
    ∀ x y, x ≠ y → (undirected X x y ↔ ∃ a, a ∈ l ∧ a.arc x y)

def mapped (g : Group n (Place n) (Label n)) (x y : Fin n) :=
  ∃ v w, g.vertex v = x ∧ g.vertex w = y ∧ g.c.logical v w

def GoodMap (a : Raw n) (X : Graph n) (o : Nat) (g : Group n (Place n) (Label n)) :=
  Inject g.vertex ∧ (∀ x, g.vertex x ∈ a.names) ∧
  (∀ x y, mapped g x y ↔ X x y ∧ a.arc x y) ∧
  ∀ x, g.c.dom x = true → 4*o ≤ x ∧ x < 4*(o + 6*a.names.length)

theorem pack (a : Raw n) (X : Graph n) (o : Nat)
    (fits : o+6*a.names.length ≤ 6*n) : ∃ g : Map n, GoodMap a X o g.asGroup := by
  classical
  let f : Ports.Frame a.V a.F a.E := ⟨a.p,a.d,a.r,a.order,
    fun x => Classical.choose (Ports.before a.order x),
    fun x => Classical.choose_spec (Ports.before a.order x),
    (allDarts a.L).idxOf,fun {_ _} e =>
      Contours.idx_unique (all_slots a.all _) (all_slots a.all _) e⟩
  let allow := fun z => decide (X (a.label (site a.p z)) (a.label (site a.p (twin z))))
  let name := fun z => o + (allDarts a.L).idxOf z
  have one : Inject name := fun {_ _} e =>
    Contours.idx_unique (all_slots a.all _) (all_slots a.all _) (Nat.add_left_cancel e)
  have bound (z : Dart a.E) : o ≤ name z ∧ name z < o+6*a.names.length := by
    have l := planar_size a.simple a.order a.sphere a.all
    have u := List.idxOf_lt_length_iff.mpr (all_slots a.all z)
    rw [all_length] at u
    simp only [Raw.names,List.length_map,name]; omega
  have num : a.U.length ≤ n := by
    simp only [Raw.names,List.length_map] at fits
    omega
  let c : Component n :=
    { V := a.V, F := a.F, E := a.E, f := f, U := a.U, W := a.W, L := a.L,
      M := allow, a := name, sphere := a.sphere, simple := a.simple, labels := a.all,
      root := a.edge, inject := one, limit := fun z => Nat.lt_of_lt_of_le (bound z).2 fits,
      size := num }
  refine ⟨⟨c,a.label⟩,a.inject,fun x => List.mem_map_of_mem (a.sphere.vertices.all x),?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨u,v,rfl,rfl,z,h,rfl,rfl⟩
      exact ⟨of_decide_eq_true h,z,rfl,rfl⟩
    rintro ⟨h,z,rfl,rfl⟩
    exact ⟨_,_,rfl,rfl,z,decide_eq_true h,rfl,rfl⟩
  · intro x m
    obtain ⟨z,e,_⟩ := tag_on.mp m
    change 4*name z = x at e
    have := bound z
    omega

variable {G : List (Group n (Place n) (Label n))}

def Packed (X : Graph n) (o : Nat) (l : List (Raw n)) (G : List (Group n (Place n) (Label n))) :=
  clean G ∧ (∀ x, zone G x = true → 4*o ≤ x) ∧
  (∀ g, g ∈ G → Inject g.vertex) ∧
  (∀ g, g ∈ G → ∀ x, g.vertex x ∈ l.flatMap Raw.names) ∧
  (∀ g, g ∈ G → ∀ h, h ∈ G → ∀ u v, g.vertex u = h.vertex v → g = h) ∧
  ∀ x y, (∃ g, g ∈ G ∧ mapped g x y) ↔ X x y ∧ ∃ a, a ∈ l ∧ a.arc x y

theorem packed (X : Graph n) (l : List (Raw n)) (o : Nat)
    (nd : (l.flatMap Raw.names).Nodup) (room : o+6*(l.flatMap Raw.names).length ≤ 6*n) :
    ∃ maps : List (Map n), Packed X o l (maps.map Map.asGroup) := by
  induction l generalizing o with
  | nil => exact ⟨[],by simp [Packed,clean,zone]⟩
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append] at room
    obtain ⟨_,distinct,off⟩ := List.nodup_append.mp (by rw [List.flatMap_cons] at nd; exact nd :
      (a.names ++ l.flatMap Raw.names).Nodup)
    obtain ⟨g,i,m,acts,range⟩ := pack a X o (by omega)
    obtain ⟨maps,cl,low,inj,mem,apart,arcs⟩ :=
      ih (o+6*a.names.length) distinct (by omega)
    refine ⟨g::maps,⟨?_,cl⟩,?_,?_,?_,?_,?_⟩
    · intro v x y
      exact Nat.not_lt_of_le (low v y) (range v x).2
    · intro v t
      rcases Bool.or_eq_true_iff.mp t with z|z
      · exact (range v z).1
      have := low v z; omega
    · intro b t
      rcases List.mem_cons.mp t with rfl|h
      · exact i
      exact inj _ h
    · intro b t v
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp t with rfl|h
      · exact List.mem_append_left _ (m v)
      exact List.mem_append_right _ (mem b h v)
    · intro b t c u v w e
      rcases List.mem_cons.mp t with rfl|t <;> rcases List.mem_cons.mp u with rfl|u
      · rfl
      · exact (off _ (m v) _ (mem c u w) e).elim
      · exact (off _ (m w) _ (mem b t v) e.symm).elim
      exact apart b t c u v w e
    · intro x y
      simp only [List.map_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left,acts,arcs,
        and_or_left]

theorem atlas_of_surface (s : Surface X) : Nonempty (Atlas X) := by
  obtain ⟨l,nd,all⟩ := s
  have cap : (l.flatMap Raw.names).length ≤ n := by
    have u : l.flatMap Raw.names ⊆ List.finRange n := by
      intro x _
      exact List.mem_iff_getElem.mpr ⟨x.val,by simp,by simp⟩
    simpa using Same.smaller nd u
  obtain ⟨m,c,_,i,_,a,t⟩ := packed X l 0 nd (by omega)
  refine ⟨⟨m,c,i,a,?_,?_⟩⟩
  · intro g hit v w e
    exact ((t _ _).mp ⟨g,hit,v,w,rfl,rfl,e⟩).1
  intro x y ne h
  exact (t x y).mpr ⟨h,(all x y ne).mp (.inl h)⟩

/-- Outstanding minor-exclusion to spherical-rotation bridge. -/
def SurfaceFromPlanarity := ∀ n (X : Graph n), planar X → Surface X

theorem at_start (geo : SurfaceFromPlanarity) (pos : 0 < n) (legal : planar X) :
    ∃ a : Atlas X, ∃ x : Index a, ∃ t i, x.Rebuilt t ∧ WrittenIndex x EmptyCache t i ∧
      bound n 1 1 (21025001*coldRate) 5 (t+i) := by
  obtain ⟨a⟩ := atlas_of_surface (geo n X legal)
  obtain ⟨x,t,y⟩ := Index.construct pos a
  obtain ⟨i,w⟩ := cold_written y
  exact ⟨_,_,_,_,y,w,scale_bill (cold_linear y) w.bill⟩

end Reach.Pairs
