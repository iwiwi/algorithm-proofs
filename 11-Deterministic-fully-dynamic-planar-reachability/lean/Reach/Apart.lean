module
public import Reach.EmbedLayer

@[expose] public section

/-! Disjoint union of deletion layers. The budget is allocated
only among components that actually have a crossing tree edge. -/
namespace Reach.Patch
open Flux Decrement
variable {V E : Type} {p : Ends V E} {S T A B O N : PredV E} {w : Nat}
    {e : E} {x y : V}

def present (p : Ends V E) (S : PredV E) (v : V) := ∃ e, S e ∧ meets p e v
def Apart (p : Ends V E) (S T : PredV E) := ∀ v, present p S v → ¬present p T v

namespace Apart
variable (d : Apart p S T)
include d

theorem flip : Apart p T S := fun v b a => d v a b

theorem excl (e : E) (m : S e) : ¬T e :=
  fun r => d _ ⟨e,m,.inl rfl⟩ ⟨e,r,.inl rfl⟩

theorem shrink (l : sub O S) (r : sub N T) : Apart p O N :=
  fun v ⟨f,a,j⟩ ⟨g,b,k⟩ => d v ⟨_,l f a,j⟩ ⟨_,r g b,k⟩

theorem restrict (s : present p S x)
    (r : Path (links p (Free.remove (Free.unite S T) e)) x y) :
    present p S y ∧ Path (links p (Free.remove S e)) x y := by
  induction r with
  | nil => exact ⟨s,.nil⟩
  | @step u v _ edge ih =>
    obtain ⟨f,⟨m,n⟩,j⟩ := edge
    have a : meets p f u ∧ meets p f v := by
      rcases j with k|k <;> simp [meets,k]
    have left := m.resolve_right (fun b => d _ ih.1 ⟨f,b,a.1⟩)
    exact ⟨⟨_,left,a.2⟩,ih.2.step ⟨_,⟨left,n⟩,j⟩⟩

theorem forest (l : Acyclic p S) (r : Acyclic p T) :
    Acyclic p (Free.unite S T) := by
  rintro e (m|m) t
  · exact l e m (d.restrict ⟨_,m,.inl rfl⟩ t).2
  · have a : sub (Free.remove (Free.unite S T) e) (Free.remove (Free.unite T S) e) :=
      fun _ x => ⟨Or.symm x.1,x.2⟩
    exact r e m (d.flip.restrict ⟨_,m,.inl rfl⟩ (a.path t)).2

end Apart

theorem separate (d : Apart p S T) {g : PredV E} {k : Nat}
    (b : Budget (fun e => Free.unite S T e ∧ g e) k) :
    ∃ i j, i+j ≤ k ∧ Budget (fun e => S e ∧ g e) i ∧ Budget (fun e => T e ∧ g e) j := by
  classical
  obtain ⟨l,n,h⟩ := b
  let U := fun x => decide (S x)
  have partition (a : List E) :
      (a.filter U).length + (a.filter (fun x => !U x)).length = a.length := by
    induction a with
    | nil => rfl
    | cons x l ih =>
      rw [List.filter_cons,List.filter_cons]
      cases U x <;> simp <;> omega
  refine ⟨_,_,Nat.le_trans (Nat.le_of_eq (partition l)) n,⟨_,Nat.le_refl _,?_⟩,⟨_,Nat.le_refl _,?_⟩⟩
  · exact fun e m => List.mem_filter.mpr ⟨h _ ⟨.inl m.1,m.2⟩,decide_eq_true m.1⟩
  · exact fun e m => List.mem_filter.mpr ⟨h _ ⟨.inr m.1,m.2⟩,by simp [U,d.flip.excl e m.1]⟩

theorem Layer.combine (l : Layer p w A O) (r : Layer p w B N) (d : Apart p A B) :
    Layer p w (Free.unite A B) (Free.unite O N) := by
  have f := d.shrink l.selected r.selected
  refine ⟨fun e t => t.imp (l.selected e) (r.selected e),f.forest l.acyclic r.acyclic,?_,?_⟩
  · have a : sub O (Free.unite O N) := fun _ t => .inl t
    have b : sub N (Free.unite O N) := fun _ t => .inr t
    exact fun e t => t.elim (fun m => a.path (l.full e m)) (fun m => b.path (r.full e m))
  · intro a k small
    obtain ⟨i,j,q,u,v⟩ := separate f small
    apply ((l.width _ _ u).union (r.width _ _ v)).sub
    · rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ q
    · exact fun _ e => e.1.imp (fun g => ⟨g,e.2⟩) (fun g => ⟨g,e.2⟩)

end Reach.Patch
