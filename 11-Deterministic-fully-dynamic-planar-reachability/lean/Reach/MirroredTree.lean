module
public import Reach.SurveyTree

@[expose] public section

/-! A uniform reflection restricts to all descendants. The
installed nodes preserve the exact terminal names and table arcs. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

variable {M : E → Rel Nat} {N : J → Rel Nat} {B W : Nat}
    {C : Bool → Panel p d r L} {D : Bool → Panel q c s A}

theorem below (x : Union R C) (y : Union S D) (i : Bool)
    (eq : (D i).area = (C i).area) : Mirror (C i) (D i) u b := by
  have inc (e) (touch : (C i).touch e) : R.touch e := by
    obtain ⟨k,t⟩ := touch; exact ⟨k,x.enlarge t⟩
  refine ⟨eq,fun e t => m.ends e (inc _ t),
    fun e f l k => m.inj e f (inc e l) (inc f k),?_,
    fun q x' t => m.same q _ (x.enlarge t),fun q x' t => m.reverse q _ (x.enlarge t)⟩
  rintro f ⟨k,t⟩
  obtain ⟨e,h,rfl⟩ := m.onto f ⟨k,y.enlarge t⟩
  exact ⟨e,⟨k,by simpa [Panel.live,site,eq,m.ends _ h] using t⟩,rfl⟩

omit m in
theorem child_bits (x : Union R C) (same : ∀ e, R.keep e = true → N (u e) = M e)
    (i : Bool) (e : E) (on : (C i).keep e = true) : N (u e) = M e :=
  same _ (x.includeEdge _ ((old_hit _ _).mpr ⟨_,on⟩))

theorem names_stable {z : Page R S u b} (g : Recut R S u b z) :
    (installed z).contacts = fun i => orderList b (R.contacts i) := by
  funext i
  change (z.band i).map (anchor q (newPins R u b)) = _
  rw [m.home_eq,g.band,Panel.contacts]
  cases b <;> simp [orderList,List.map_reverse]

variable [DecidableEq E] [DecidableEq J]

theorem table {z : Page R S u b} (g : Recut R S u b z)
    (same : ∀ e, R.keep e = true → N (u e) = M e) (t : Table M B W R) :
    ∃ v : Table N B W (installed z), v.arcs = t.arcs := by
  have small : (installed z).small B := by
    intro x h
    change S.area x = true at h
    rw [m.area] at h
    exact t.small _ h
  exact ⟨⟨small,(recount g).symm ▸ t.width,t.arcs,m.revalidate g same t.ok⟩,rfl⟩

end Mirror
end Reach.Tape
