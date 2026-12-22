module
public import Reach.DepthNested

@[expose] public section

/-! Intervals of newly discovered vertices lie in the segment occupied by that recursive call. Distinct intervals are disjoint or strictly nested. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

def ranged (S : State) (x i j : Nat) := i ≤ pre S x ∧ pre S x < post S x ∧ post S x < j

theorem Run.bounds (h : Run E S L T) (d : new S T y) : ranged T y S.2 T.2 := by
  induction h with
  | nil => exact (d.1 d.2).elim
  | skip _ _ ih => exact ih d
  | @take S R T U p x _ a b i j =>
    obtain ⟨w,o,_,e⟩ := emerged a b
    rcases split d U p x with rfl|h|h
    · simp [ranged,pre,post,e]; omega
    · have k := i h
      have eq := (first_fresh a b h).2
      change ranged U y (S.2+1) U.2 at k
      simp only [ranged,pre,post,eq] at k ⊢
      omega
    have k : ranged T y (U.2+1) T.2 := j h
    unfold ranged at *; omega

def sits (S : State) (x y : Nat) := pre S x < pre S y ∧ post S y < post S x
def separate (S : State) (x y : Nat) :=
  x=y ∨ sits S x y ∨ sits S y x ∨ post S x < pre S y ∨ post S y < pre S x

theorem separate.swap (q : separate S x y) : separate S y x := by
  unfold separate at *; grind

theorem changed (a : Run E (enter S p x) (next E x) U)
    (b : Run E (leave U p x S.2) R T) (t : new (enter S p x) U y) :
    ranged T y (S.2+1) U.2 := by
  have h := (first_fresh a b t).2
  simp only [ranged,pre,post,h]
  exact a.bounds t

theorem Run.compare (h : Run E S L T) (m : new S T y) (n : new S T z) :
    separate T y z := by
  induction h with
  | nil => exact (m.1 m.2).elim
  | skip _ _ ih => exact ih m n
  | @take S R T U p x _ a b i j =>
    obtain ⟨w,o,_,e⟩ := emerged a b
    have t : pre T x = S.2 := by rw [pre,e]
    have u : post T x = U.2 := by rw [post,e]
    have early : ∀ v, new (enter S p x) U v → sits T x v := by
      intro v k
      have h := changed a b k
      unfold ranged at h; unfold sits; omega
    have late : ∀ v, new (leave U p x S.2) T v → U.2 < pre T v := fun _ k => (b.bounds k).1
    have cross : ∀ u v, new (enter S p x) U u → new (leave U p x S.2) T v → post T u < pre T v :=
      fun _ _ h k => Nat.lt_trans (changed a b h).2.2 (late _ k)
    rcases split m U p x with rfl|f|f <;> rcases split n U p x with rfl|g|g
    · exact .inl rfl
    · exact .inr (.inl (early _ g))
    · exact .inr (.inr (.inr (.inl (by rw [u]; exact late _ g))))
    · exact .inr (.inr (.inl (early _ f)))
    · have k := i f g
      have q := (first_fresh a b f).2
      have r := (first_fresh a b g).2
      simpa only [separate,sits,pre,post,q,r] using k
    · exact .inr (.inr (.inr (.inl (cross _ _ f g))))
    · exact .inr (.inr (.inr (.inr (by rw [u]; exact late _ f))))
    · exact .inr (.inr (.inr (.inr (cross _ _ g f))))
    exact j f g

end Reach.DF
