module
public import Reach.ForkIndex

@[expose] public section

/-! The high and low records are actual returns whenever any return exists. Otherwise both sentinels are certified. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}
namespace Layout
noncomputable section
variable (D : Layout F)

def spans := D.bs.map (span D.es)
def localSpan (a : B) := span D.es (D.arm a)
def row (a : B) := decorate D.spans (D.localSpan a)

theorem spans_iff (z : Span) : z ∈ D.spans ↔ ∃ a, D.localSpan a = z := by
  simp [spans,localSpan,D.listed]; grind

theorem rows_iff (z : Row) : z ∈ rows D.bs D.es ↔ ∃ a, D.row a = z := by
  change z ∈ D.spans.map (decorate D.spans) ↔ _
  simp [row,D.spans_iff]; grind

theorem rival_iff (a b : B) : rival (D.localSpan a) (D.localSpan b) ↔ F.rivals a b := by
  change (gate (D.arm a) = gate (D.arm b) ∧ name (D.arm a) ≠ name (D.arm b)) ↔ _
  rw [D.groups]
  exact and_congr_right fun _ => not_congr ⟨D.distinct _ _,by rintro rfl; rfl⟩

theorem extrema (k : F.ret a e) :
    ∃ l t, Extrema F.height (F.ret a) l t ∧ lo (D.localSpan a) = F.height l ∧
      hi (D.localSpan a) = F.height t ∧ focus (D.row a) = node (D.leaf t) := by
  have m : D.leaf e ∈ D.es ∧ holds (D.arm a) (D.leaf e) := ⟨D.has _,(D.inside ..).mpr k⟩
  obtain ⟨u,d,⟨p,r⟩,x⟩ := (Range.selected holdIndex false ht D.es (D.arm a)).witness m
  obtain ⟨v,g,⟨q,w⟩,y⟩ := (Range.selected holdIndex true ht D.es (D.arm a)).witness m
  obtain ⟨l,rfl⟩ := (D.leaves _).mp p
  obtain ⟨t,rfl⟩ := (D.leaves _).mp q
  change bottom _ _ = _ at d
  change peak _ _ = _ at g
  refine ⟨l,t,⟨(D.inside ..).mp r,(D.inside ..).mp w,?_⟩,?_⟩
  · intro f h
    have z : D.leaf f ∈ D.es ∧ holds (D.arm a) (D.leaf f) := ⟨D.has _,(D.inside ..).mpr h⟩
    rw [←D.height,←D.height,←D.height]
    exact ⟨x _ z,y _ z⟩
  simp only [lo,hi,focus,topId,row,decorate,localSpan,span,d,g,Option.getD_some,D.height,node,
    ident,true_and]

theorem empty (h : ¬∃ e, F.ret a e) :
    lo (D.localSpan a) = F.gate (F.owner a) ∧ hi (D.localSpan a) = 0 := by
  have empty_sel : ∀ b, Range.select holdIndex b ht D.es (D.arm a) = none := by
    intro b
    have q := (Range.selected holdIndex b ht D.es (D.arm a)).hit
    apply Option.not_isSome_iff_eq_none.mp
    intro r
    obtain ⟨z,k,u⟩ := q.mp r
    obtain ⟨e,rfl⟩ := (D.leaves _).mp k
    exact h ⟨_,(D.inside ..).mp u⟩
  have l : bottom D.es (D.arm a) = none := empty_sel _
  have u : peak D.es (D.arm a) = none := empty_sel _
  simp [localSpan,span,lo,hi,l,u,ht,D.level]

end
end Layout

end Reach.LR
