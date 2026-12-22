module
public import Reach.EdgeLayer

@[expose] public section

/-! Greedy packing of edge groups. Two different vertex weightings prevent concentrated incidences from breaking balance. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep
variable {V E : Type} {G : Rel V} {J A B D : PredV E} {p q : E → V}
  {e f : E} {u v : V} {P Q Z : PredV V} {R : Nat}

theorem single_rim (h : ∀ v, pins p q e v → Z v) :
    rim (pins p q) J (atom e) ⊑ Z := by
  rintro v ⟨⟨f,g,t⟩,_⟩
  change f=e at g
  exact h _ (g ▸ t)

theorem rim_union {m : E → PredV V} (a : rim m J A ⊑ P) (b : rim m J B ⊑ P) :
    rim m J (A ⋓ B) ⊑ P := by
  rintro v ⟨⟨e,k,t⟩,f,⟨w,j⟩,q⟩
  rcases k with k|k
  · exact a _ ⟨⟨_,k,t⟩,f,⟨w,fun n => j (.inl n)⟩,q⟩
  exact b _ ⟨⟨_,k,t⟩,f,⟨w,fun n => j (.inr n)⟩,q⟩

variable [Listed E]

def can_fill (m : E → PredV V) (J : PredV E) (P : PredV V) :=
  ∀ e, J e → ∃ A, A e ∧ A ⊑ J ∧ rim m J A ⊑ P ∧ 4*size A ≤ 3*size J

theorem pieces_light (c : carried G J p q) (s : both G)
    (a : balanced G J p P) (b : balanced G (caught J p P) q Q) (w : 2 ≤ size J) :
    can_fill (pins p q) J (P ⋓ Q) := by
  intro e z
  by_cases h : ∃ v, pins p q e v ∧ ¬(P ⋓ Q) v
  · obtain ⟨v,t,k⟩ := h
    let U := isle G (compl (P ⋓ Q)) v
    have r := closed_isle G (P ⋓ Q) v
    exact ⟨chunk p q J U,touch_in z t (isle_stays k),fun _ t => t.1,
      chunk_rim c s r,chunk_light c s a b (isle_region s _ _) (fun _ f => f.1) r⟩
  exact ⟨atom e,rfl,fun _ t => (show _ = e from t).symm ▸ z,single_rim
    (fun v t => Classical.byContradiction fun f => h ⟨v,t,f⟩),by rw [atom_size]; omega⟩

theorem accumulate {m : E → PredV V} (f : can_fill m J P)
    {A : PredV E} (j : A ⊑ J) (h : rim m J A ⊑ P) (b : 8*size A ≤ 7*size J) :
    ∃ B, B ⊑ J ∧ rim m J B ⊑ P ∧ size J ≤ 8*size B ∧ 8*size B ≤ 7*size J := by
  by_cases t : size J ≤ 8*size A
  · exact ⟨A,j,h,t,b⟩
  have n : A ≠ J := fun e => t (by rw [e]; omega)
  obtain ⟨e,g,l⟩ := j.diff n
  obtain ⟨D,d,u,r,c⟩ := f _ g
  have k := merge_bound A D
  have lt : size A < size (A ⋓ D) :=
    size_lt (fun _ a => .inl a) ⟨_,.inr d,l⟩
  have top := (j.join u).size
  exact accumulate f (j.join u) (rim_union h r) (by omega)
termination_by size J - size A
decreasing_by omega

structure Division (m : E → PredV V) (J A : PredV E) (w : Nat) : Prop where
  contained : A ⊑ J
  left : 8*size A ≤ 7*size J
  right : 8*size (J ⊟ A) ≤ 7*size J
  border : order m J A ≤ w

theorem divide [Listed V] (a : allowed G) (s : both G) (k : clean G) (pos : 0 < R)
    (c : carried G J p q) (w : 2 ≤ size J) :
    ∃ A, Division (pins p q) J A (2*(size (endAt G)/R + 4*R)) := by
  obtain ⟨P,b,t⟩ := weighted_cut a s k pos J p
  obtain ⟨Q,d,u⟩ := weighted_cut a s k pos (caught J p P) q
  have h := pieces_light c s b d w
  let O := fun _ : E => False
  have m : rim (pins p q) J O ⊑ P ⋓ Q := by rintro _ ⟨⟨_,h,_⟩,_⟩; cases h
  obtain ⟨B,j,z,l,r⟩ := accumulate h (A:=O) (fun _ a => a.elim) m (by simp [O,size_empty])
  have y := minus_size j
  exact ⟨B,j,r,by omega,Nat.le_trans z.size (Nat.le_trans (merge_bound P Q) (by omega))⟩

end Reach.Paths
