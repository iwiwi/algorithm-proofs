module
public import Reach.Fees

@[expose] public section

/-! Topology vertices keep their physical centre names. -/
namespace Reach.Thirds
open Flux Tape
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {j : Point V E → Nat} {k : Point Y J → Nat} {u : E → J}
    {v : V} {w : Y} {b : Bool} {x : Dart E}

def tag (j : Point V E → Nat) (v : V) := j (.inl v)

theorem tag_inj (i : Inject j) : Inject (tag j) :=
  fun h => Sum.inl.inj (i h)

open Classical in
noncomputable def tags (j : Point V E → Nat) (f : Signal V) : Signal Nat :=
  fun s => decide (∃ v, tag j v = s ∧ f v = true)

theorem tag_on {a : Signal V} {l : Nat} :
    tags j a l = true ↔ ∃ v, tag j v = l ∧ a v = true := by
  classical
  rw [tags,decide_eq_true_eq]

theorem tag_iff (i : Inject j) (a : Signal V) :
    tags j a (tag j v) = a v := by
  apply Bool.eq_iff_iff.mpr
  rw [tag_on]
  exact ⟨fun ⟨_,e,g⟩ => tag_inj i e ▸ g,fun h => ⟨_,rfl,h⟩⟩

noncomputable def inflate (p : Ends V E) (j : Point V E → Nat) (a : Signal Nat) :=
  VertexTree.labels p j (a ∘ tag j)

theorem inflate_on {a : Signal Nat} {l : Nat} :
    inflate p j a l = true ↔ ∃ x, j x = l ∧ a (tag j (owner p x)) = true := by
  classical
  unfold inflate
  rw [VertexTree.labels,decide_eq_true_eq]
  rfl

theorem inflate_labels (i : Inject j) (p : Ends V E) (a : Signal V) :
    inflate p j (tags j a) = VertexTree.labels p j a := by
  have eq : tags j a ∘ tag j = a := funext (fun _ => tag_iff i a)
  rw [inflate,eq]

namespace VertexTree
variable [DecidableEq V] {t : PredV E}

noncomputable def display (j : Point V E → Nat) : VertexTree V → Layout
  | .leaf v => .leaf (tags j (unit v))
  | .fork a c => .fork (tags j a) (fun i => display j (c i))

theorem display_area (z : VertexTree V) : (z.display j).area = tags j z.set := by cases z <;> rfl

theorem display_depth (z : VertexTree V) : (z.display j).height = z.height := by
  induction z with
  | leaf => rfl
  | fork _ _ ih => rw [display,Layout.height,ih,ih,height]

theorem as_image (i : Inject j) (p : Ends V E) (z : VertexTree V) :
    (z.display j).maps (inflate p j) = z.expand p j := by
  induction z with
  | leaf => rw [display,Layout.maps,inflate_labels i]; rfl
  | fork a c ih =>
    rw [display,Layout.maps,inflate_labels i,expand]
    exact congrArg _ (funext ih)

theorem split (i : Inject j) (z : VertexTree V) (h : z.valid p t) :
    (z.display j).Partition := by
  induction z with
  | leaf v => exact ⟨_,tag_on.mpr ⟨v,rfl,by simp [unit]⟩⟩
  | fork a c ih =>
    rw [valid] at h
    refine ⟨⟨?_,?_⟩,fun b => ih b (h.2.2 b)⟩
    · intro l
      simp only [display_area,tag_on]
      constructor
      · rintro ⟨v,rfl,g⟩
        obtain ⟨r,q⟩ := (h.1.either _).mp g
        exact ⟨r,_,rfl,q⟩
      · rintro ⟨b,v,rfl,q⟩
        exact ⟨_,rfl,h.1.subset _ _ q⟩
    · intro b d l
      simp only [display_area,tag_on]
      rintro ⟨v,rfl,g⟩ ⟨w,e,f⟩
      obtain rfl := tag_inj i e
      exact h.1.disjoint _ _ _ g f

end VertexTree
end Reach.Thirds
