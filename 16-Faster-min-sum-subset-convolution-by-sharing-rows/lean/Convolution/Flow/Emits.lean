module

public import Convolution.Flow.Act

@[expose] public section
set_option autoImplicit false

/-! Typed producer rules. Temporary space adds over preprocessing
and takes a maximum over sibling calls, with a stack for the list. -/

namespace MSSC
variable {A B C I J : Type} [Model A] [Model B] [Model C]

theorem Traffic.pad {p x l a b t s} (h : Traffic p x l a b) (ht : a ≤ t) (hs : b ≤ s) :
    Traffic p x l t s := by
  cases h with
  | send f g e r => exact .send f g (Nat.le_trans e ht) (Nat.le_trans r hs)
  | prep f g h e r => exact .prep f g h (Nat.le_trans e ht) (Nat.le_trans r hs)
  | nil e r => exact .nil (Nat.le_trans e ht) (Nat.le_trans r hs)
  | cons f g e r => exact .cons f g (Nat.le_trans e ht) (Nat.le_trans r hs)

theorem Traffic.count {p x l a b} (h : Traffic p x l a b) : l.length ≤ a := by
  induction h with
  | send | prep => omega
  | nil => exact Nat.zero_le _
  | cons => rw [List.length_append]; omega

def Emits (p : Producer) (x : A) (l : List B) (t s : Nat) :=
  ∀ d, fits x d → ∃ w, Linked l w ∧ Traffic p d w t s

namespace Emits
variable {p : Producer} {x : A} {y : B} {l : List C} {a b t s : Nat}

theorem pad (h : Emits p x l a b) (ht : a ≤ t) (hs : b ≤ s) :
    Emits p x l t s := by
  intro d hd
  obtain ⟨w,hw,g⟩ := h d hd
  exact ⟨w,hw,g.pad ht hs⟩

theorem send {q} (h : Performs q x l t) :
    Emits (.send q) x l (t+l.length+1) (t+l.length+1) := by
  intro d hd
  obtain ⟨w,⟨u,rfl,hu⟩,g⟩ := h d hd
  refine ⟨_,?_,.send g (Run.space g) ?_ ?_⟩ <;> rw [Datum.get_items]
  · exact hu
  all_goals exact Nat.le_of_eq (by rw [Linked.length hu])

theorem prep {q} (h : Performs q x y a) (g : Emits p y l t s) :
    Emits (.prep q p) x l (a+t+1) (a+s+1) := by
  intro d hd
  obtain ⟨w,hw,h⟩ := h d hd
  obtain ⟨u,hu,g⟩ := g w hw
  exact ⟨_,hu,.prep h (Run.space h) g (Nat.le_refl _) (Nat.le_refl _)⟩

theorem many {xs : List B} {f : B → List C} {c : B → Nat}
    (step : ∀ u ∈ xs, Emits p (x,u) (f u) (c u) s) :
    Emits (.many p) (x,xs) (xs.flatMap f) (mass xs (fun u => c u+1)+1) (s+xs.length+1) := by
  intro d hd
  obtain ⟨u,_,rfl,hu,⟨v,rfl,hv⟩⟩ := hd
  change Linked xs v at hv
  change fits x u at hu
  induction hv with
  | nil => exact ⟨[],.nil,.nil (by simp) (by omega)⟩
  | @cons y t l r hy _ ih =>
    obtain ⟨w,hw,h⟩ := step y (by simp) (.pair u t) (fits_pair hu hy)
    obtain ⟨z,hz,g⟩ := ih fun b hb => step b (List.mem_cons_of_mem y hb)
    rw [List.flatMap_cons]
    exact ⟨_,hw.append hz,.cons h g (by rw [mass_cons]; omega) (by simp; omega)⟩

end Emits
end MSSC
