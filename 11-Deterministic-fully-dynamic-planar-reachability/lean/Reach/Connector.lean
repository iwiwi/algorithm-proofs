module
public import Reach.Archive

@[expose] public section

/-! Reconstruct the crossing arcs from one child's boundary list.
The construction does not filter the full graph during a query. -/
namespace Reach.Tape
open Flux Words Ribbons Contours Signs
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat}

structure Sources (p : Ends Nat E) (M : E → Rel Nat) where
  arcs : E → List Arc
  pair : ∀ e, (arcs e).length ≤ 2
  relation : ∀ e, plain (graph (arcs e)) = M e
  direction : Oriented p M

def Panel.direct (R : Panel p d r L) (s : Sources p M) := R.edges.flatMap s.arcs

def connectors (R : Panel p d r L) (C : Bool → Panel p d r L) :=
  ((C false).pins.map (fun x => ((C false).port x).1)).filter R.keep

def strips (R : Panel p d r L) (C : Bool → Panel p d r L) (s : Sources p M) :=
  (connectors R C).flatMap s.arcs

theorem connector_count (R : Panel p d r L) (C : Bool → Panel p d r L) :
    (connectors R C).length ≤ (C false).count := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simp [Panel.pin_count]

theorem strip_count (R : Panel p d r L) (C : Bool → Panel p d r L) (s : Sources p M) :
    (strips R C s).length ≤ 2*(C false).count :=
  Nat.le_trans (flat_bound _ _ _ (fun e _ => s.pair e)) (Nat.mul_le_mul_left _ (connector_count R C))

theorem connector_eq (z : Union R C) (e : E) :
    e ∈ connectors R C ↔ betweenEdges R C e := by
  rw [connectors,List.mem_filter]
  constructor
  · rintro ⟨m,l⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact ⟨l,(z.localBit ((C false).active x)).trans ((C false).cut x)⟩
  intro h
  obtain ⟨b,t⟩ := z.banks
  let e' : Strip R C := ⟨e,h⟩
  have l : ∃ x : DoublePins C, x.1 = false ∧ (mergedPins C x).1 = e := by
    cases k : (b e').1.1
    · exact ⟨_,k,by rw [t.left]⟩
    have alt : (b e').2.1 = false := by
      cases g : (b e').2.1
      · rfl
      · exact False.elim (t.separate e' (k.trans g.symm))
    exact ⟨_,alt,by rw [t.right]⟩
  obtain ⟨⟨i,x⟩,y,q⟩ := l
  change i = false at y; subst i
  exact ⟨List.mem_map.mpr ⟨x,(C false).pin_all x,q⟩,h.1⟩

theorem realize_edges (s : Sources p M) (l : List E) (x y : Nat) :
    plain (graph (l.flatMap s.arcs)) x y ↔ ∃ e, e ∈ l ∧ M e x y := by
  rw [Sparse.proj]
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨e,h,w⟩ := List.mem_flatMap.mp m
    exact ⟨e,h,by rw [← s.relation]; exact Sparse.proj.mpr ⟨t,w⟩⟩
  rintro ⟨e,h,a⟩
  rw [← s.relation] at a
  obtain ⟨t,q⟩ := Sparse.proj.mp a
  exact ⟨t,List.mem_flatMap.mpr ⟨e,h,q⟩⟩

theorem direct_eq (s : Sources p M) :
    plain (graph (R.direct s)) = R.relation M := by
  funext x y
  apply propext
  rw [Panel.direct,realize_edges]
  simp [Panel.edges,Panel.relation,R.page.region.labels]

theorem strip_eq (z : Union R C) (s : Sources p M) :
    plain (graph (strips R C s)) = join (inter R C M) := by
  funext x y
  apply propext
  rw [strips,realize_edges]
  simp only [connector_eq z]
  exact ⟨fun ⟨e,h,t⟩ => ⟨⟨e,h⟩,t⟩,fun ⟨b,h⟩ => ⟨b.val,b.property,h⟩⟩

theorem on_front (z : Union R C) (o : Oriented p M) :
    supports (join (inter R C M)) (front C) := by
  obtain ⟨b,t⟩ := z.banks
  rintro x y ⟨e,h⟩
  have l := front_of_pin (b e).1
  have r := front_of_pin (b e).2
  rw [t.left] at l
  rw [t.right] at r
  change front C (p e.val).1 at l
  change front C (p e.val).2 at r
  rcases o e.val _ _ h with u|u
  · rw [u] at l r; exact ⟨l,r⟩
  · rw [u] at l r; exact ⟨r,l⟩

end Reach.Tape
