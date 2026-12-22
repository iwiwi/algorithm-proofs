module
public import Reach.Preserve

@[expose] public section

/-! Counting distinct affected subtrees by bounding lists. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

def inside (B : V → VertexTree V) (R : PredV V) (w : VertexTree V) :=
  ∃ x, R x ∧ B x = w

omit [DecidableEq V] in
theorem unit_budget {A : Type} {P : PredV A} (u : ∀ a b, P a → P b → a = b) :
    Budget P 1 := by
  by_cases h : ∃ a, P a
  · obtain ⟨a,q⟩ := h
    exact ⟨[a],Nat.le_refl _,fun _ g => List.mem_singleton.mpr (u _ _ g q)⟩
  exact ⟨[],Nat.zero_le _,fun x q => (h ⟨x,q⟩).elim⟩

omit [DecidableEq V] in
theorem push {A F : Type} {P : PredV A} {Q : PredV F} (b : Budget P i) (f : A → F)
    (g : ∀ y, Q y → ∃ x, P x ∧ f x = y) : Budget Q i := by
  obtain ⟨l,r,d⟩ := b
  refine ⟨l.map f,by simpa,?_⟩
  intro y q
  obtain ⟨x,w,e⟩ := g y q
  exact List.mem_map.mpr ⟨x,d _ w,e⟩

theorem plus_four (h : Compare p K e R L M B C k) (m : PredV E)
    (d : Budget (inside C R) i) : Budget (inside C (enlarge p K R B m)) (i+4) := by
  let A (f : E) (w : VertexTree V) := ∃ x y, leaves p K R f x y ∧ C y = w
  have paid (f) : Budget (A f) 1 := by
    apply unit_budget
    rintro _ _ ⟨x,y,u,rfl⟩ ⟨v,w,z,rfl⟩
    rw [(u.unique z).2]
  apply (d.union (neighborhood h.region.four A paid)).sub (Nat.le_refl _)
  rintro _ ⟨z,(u|⟨f,x,y,q,_,l⟩),rfl⟩
  · exact .inl ⟨_,u,rfl⟩
  exact .inr ⟨_,⟨_,_,q⟩,_,_,q,(h.agree.outside h.old.closed h.new.closed q.2.2.2).mp
    (h.old.parts.co.mp l)⟩

theorem plus_here (h : Frame p K e R L B k) (r : Region p K e R) (m : PredV E)
    (d : Budget (inside B R) i) : Budget (inside B (enlarge p K R B m)) (i+4) :=
  plus_four ⟨r,h,h,fun _ _ => rfl⟩ m d

theorem up_count (s : Parts p L B k) (a : selection p L B m)
    (d : Budget (inside B R) i) : Budget (inside (contract p B m) R) i := by
  apply push d (fun t => contract p B m (pin t))
  rintro _ ⟨x,t,rfl⟩
  exact ⟨_,⟨x,t,rfl⟩,constant a (s.fix _)⟩

omit [DecidableEq V] in
theorem first_count (p : Ends V E) (e : E) (B : V → VertexTree V) :
    Budget (inside B (meets p e)) 2 := by
  refine ⟨[B (p e).1,B (p e).2],Nat.le_refl _,?_⟩
  rintro _ ⟨x,(rfl|rfl),rfl⟩ <;> simp

end Reach.Pairs
