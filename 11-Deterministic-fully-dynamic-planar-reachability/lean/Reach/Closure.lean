module
public import Reach.Shores

@[expose] public section

/-! The inside is a union of whole parts. Its old and new versions
share the edges both of whose labels differ from the edit. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

structure Version (K : List E) (e : E) (L : List E) : Prop where
  sub : L ⊆ K
  rest : ∀ f, f ∈ K → f ≠ e → f ∈ L

def Closed (B : V → VertexTree V) (R : PredV V) :=
  ∀ x y, B x = B y → R x → R y

def Stable (B C : V → VertexTree V) (R : PredV V) :=
  ∀ x, ¬ R x → B x = C x

structure Frame (p : Ends V E) (K : List E) (e : E) (R : PredV V)
    (L : List E) (B : V → VertexTree V) (k : Nat) : Prop where
  ver : Version K e L
  parts : Parts p L B k
  closed : Closed B R

omit [DecidableEq V] in
theorem onedge (j : joins p f x y) : meets p f x ∧ meets p f y := by
  rcases j with r|r <;> simp [meets,r]

omit [DecidableEq V] in
theorem leaves.unique (l : leaves p K R f x y) (c : leaves p K R f u v) :
    x = u ∧ y = v := by
  unfold leaves joins at *
  grind

omit [DecidableEq V] in
theorem Stable.symm (a : Stable B C R) : Stable C B R := fun _ h => (a _ h).symm

omit [DecidableEq V] in
theorem Stable.outside (a : Stable B C R) (o : Closed B R) (z : Closed C R)
    (b : ¬ R x) : B x = B y ↔ C x = C y := by
  constructor
  · intro h
    rw [← a _ b,← a _ (fun g => b (o _ _ h.symm g)),h]
  intro h
  rw [a _ b,a _ (fun g => b (z _ _ h.symm g)),h]

omit [DecidableEq V] in
theorem Closed.transfer (c : Closed B R) (a : Stable B C R) (z : Closed C R)
    (h : Closed B S) (r : ∀ x, R x → S x) : Closed C S := by
  intro x y eq sx
  apply Classical.byContradiction
  intro sy
  exact sy (h x y (((a.outside c z (fun g => sy (r y g))).mpr eq.symm).symm) sx)

namespace Frame
variable (h : Frame p K e R L B k)
include h

theorem apart (l : R x) (g : ¬R y) : rep B x ≠ rep B y :=
  fun u => g (h.closed _ _ (h.parts.eq.mp u) l)

theorem straddles (r : Region p K e R) (l : leaves p K R f x y) :
    f ∈ live p L B := by
  apply in_live.mpr
  refine ⟨h.ver.rest _ l.1 (r.different l),?_⟩
  have d := h.apart l.2.2.1 l.2.2.2
  rcases l.2.1 with u|u <;> rw [u]
  · exact d
  exact Ne.symm d

theorem outPair (r : Region p K e R) (l : leaves p K R f x y) :
    f ∈ exits p L B x ∧ f ∈ exits p L B y := by
  have a := onedge (joins_map l.2.1 (rep B))
  exact ⟨(star_mem _ _ _ _).mpr ⟨h.straddles r l,a.1⟩,
    (star_mem _ _ _ _).mpr ⟨h.straddles r l,a.2⟩⟩

theorem external (r : Region p K e R) (q : ¬R x) (u : cell B x y = true) :
    ¬R y ∧ bankOf p K e x = bankOf p K e y := by
  have outside : ∀ z, cell B x z = true → ¬R z :=
    fun z b a => q (h.closed _ _ (h.parts.same _ _ b) a)
  refine ⟨outside y u,?_⟩
  apply path_const _ _ (h.parts.conn _ _ _ (h.parts.inside _) u)
  rintro _ _ ⟨f,⟨l,v⟩,j⟩
  apply stays (t:=member K) (h.ver.sub l) j
  rintro rfl
  exact outside _ (Bool.and_eq_true_iff.mp v).1 r.ends.1

end Frame
end Reach.Pairs
