module
public import Reach.EdgeChoice

@[expose] public section

/-! Inductive width of an ordering of arcs. Every interval uses two prefix cuts. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep
variable {V E : Type} {G : Rel V} {J A B D : PredV E} {p q : E → V}
  {e f : E} {u v : V} {P Q Z : PredV V} {R : Nat}

def atList (m : E → PredV V) (L : List E) : PredV V :=
  fun x => ∃ e ∈ L, m e x

def shared (m : E → PredV V) (L R : List E) := atList m L ⋒ atList m R

def Width (m : E → PredV V) (k : Nat) (L : List E) :=
  ∀ U W, L = U ++ W → size (shared m U W) ≤ k

variable {m : E → PredV V} {k h : Nat} {L K U W : List E}

theorem at_append : atList m (L ++ K) v ↔ atList m L v ∨ atList m K v := by
  simp [atList,List.mem_append,or_and_right,exists_or]

theorem listed_touch (a : Lists A L) : atList m L = touch m A := by
  funext v; apply propext; simp only [atList,touch,a.2]

theorem listed_shared (a : Lists A L) (b : Lists (J ⊟ A) K) :
    shared m L K = rim m J A := by
  rw [shared,listed_touch a,listed_touch b,rim]

theorem listed_concat (a : Lists A L) (b : Lists (J ⊟ A) K) (h : A ⊑ J) :
    Lists J (L ++ K) := by
  refine ⟨List.nodup_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
  · rintro x w y t rfl
    exact ((b.2 _).mp t).2 ((a.2 _).mp w)
  intro x
  rw [List.mem_append,a.2,b.2]
  change (A ⋓ J ⊟ A) x ↔ _
  rw [h.cover]

variable [Listed V]

theorem Width.tiny (m : E → PredV V) (k) (w : L.length ≤ 1) : Width m k L := by
  rintro U W rfl
  apply Nat.le_trans _ (Nat.zero_le k)
  apply Nat.le_of_eq
  apply count_zero
  rintro ⟨x,⟨e,a,_⟩,f,b,_⟩
  rw [List.length_append] at w
  have u := List.length_pos_of_mem a
  have v := List.length_pos_of_mem b
  omega

theorem Width.append (l : Width m k L) (r : Width m k K) (w : size (shared m L K) ≤ h) :
    Width m (k+h) (L ++ K) := by
  intro P Q e
  rcases List.append_eq_append_iff.mp e with ⟨B,rfl,rfl⟩|⟨B,rfl,rfl⟩
  · have t : shared m (L ++ B) Q ⊑ shared m B Q ⋓ shared m L (B ++ Q) := by
      intro x c
      rcases at_append.mp c.1 with b|b
      · exact .inr ⟨b,at_append.mpr (.inr c.2)⟩
      exact .inl ⟨b,c.2⟩
    exact Nat.le_trans t.size (Nat.le_trans (merge_bound _ _) (Nat.add_le_add (r _ _ rfl) w))
  have t : shared m P (B ++ K) ⊑ shared m P B ⋓ shared m (P ++ B) K := by
    intro x c
    rcases at_append.mp c.2 with b|b
    · exact .inl ⟨c.1,b⟩
    exact .inr ⟨at_append.mpr (.inl c.1),b⟩
  exact Nat.le_trans t.size (Nat.le_trans (merge_bound _ _) (Nat.add_le_add (l _ _ rfl) w))

def exposed (m : E → PredV V) (L K U : List E) :=
  shared m K (L ++ U)

theorem Width.interval (l : Width m k (L ++ K ++ U)) :
    size (exposed m L K U) ≤ 2*k := by
  have a := l (L ++ K) U rfl
  have b := l L (K ++ U) (List.append_assoc _ _ _)
  have t : exposed m L K U ⊑ shared m (L ++ K) U ⋓ shared m L (K ++ U) := by
    intro x c
    rcases at_append.mp c.2 with b|b
    · exact .inr ⟨b,at_append.mpr (.inl c.1)⟩
    exact .inl ⟨at_append.mpr (.inr c.1),b⟩
  rw [Nat.two_mul]
  exact Nat.le_trans t.size (Nat.le_trans (merge_bound _ _) (Nat.add_le_add a b))

end Reach.Paths
