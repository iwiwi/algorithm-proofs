module
public import Reach.HowMany

@[expose] public section

/-! Repair a whole matching level with two enlargements. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

variable {A : V → VertexTree V}

inductive Occurs (t : VertexTree V) : VertexTree V → Prop where
  | here : Occurs t t
  | under {a : Signal V} {c : Bool → VertexTree V} (b : Bool) : Occurs t (c b) → Occurs t (.fork a c)

def stored (B : V → VertexTree V) (t : VertexTree V) := ∃ x, Occurs t (B x)
def diff (B C : V → VertexTree V) (t : VertexTree V) := stored C t ∧ ¬stored B t

omit [DecidableEq V] in
theorem chain (l : Budget (diff A B) i) (r : Budget (diff B C) j) :
    Budget (diff A C) (i+j) := by
  apply (l.union r).sub (Nat.le_refl _)
  rintro t ⟨h,g⟩
  by_cases m : stored B t
  · exact .inl ⟨m,g⟩
  exact .inr ⟨h,m⟩

theorem kept_below (s : Parts p L B k) (a : selection p L B m) {t : VertexTree V}
    (l : stored B t) : stored (contract p B m) t := by
  obtain ⟨x,h⟩ := l
  refine ⟨x,?_⟩
  rcases choices a x with ⟨_,g⟩|⟨f,_,u,g⟩ <;> rw [g]
  · exact h
  rcases u with u|u <;> rw [s.eq.mp u] at h
  · exact .under false h
  exact .under true h

theorem rise {t : VertexTree V} (a : selection p L B m)
    (l : Occurs t (contract p B m x)) : stored B t ∨ t = contract p B m x := by
  rcases choices a x with ⟨_,g⟩|⟨f,_,_,g⟩ <;> rw [g] at l ⊢
  · exact .inl ⟨_,l⟩
  unfold fused pair at l
  cases l with
  | here => exact .inr rfl
  | under b h =>
    left; cases b
    · exact ⟨(p f).1,h⟩
    exact ⟨(p f).2,h⟩

theorem double (h : Compare p K e R L M B C k) (nd : L.Nodup) (nd' : M.Nodup)
    (a : full p L B m) (q : Budget (inside C R) i) :
    ∃ n S, full p M C n ∧
      Compare p K e S L M (contract p B m) (contract p C n) (k+1) ∧
      Budget (inside (contract p C n) S) (i+8) := by
  have u := h.wider m a.toMatching
  have b := h.old.lock a.toMatching
  obtain ⟨n,l,v⟩ := u.extend nd nd' a b
  have z := (u.symm.wider n l.toMatching).symm
  have b' := u.new.lock l.toMatching
  have b'' := keep_even u.new b l.toMatching (fun _ t => (v _ t).mp)
  refine ⟨_,_,l,z.next a.toMatching l.toMatching b'' b' (fun f t => ?_),?_⟩
  · exact v f ⟨fun g => t.1 (.inl g),fun g => t.2 (.inl g)⟩
  exact up_count h.new.parts l.toMatching
    (plus_here u.new u.region n (plus_four h m q))

end Reach.Pairs
