module
public import Reach.TwinStep

@[expose] public section

/-! Dynamic vertex trees. The edited forest may be the larger or the
smaller of the two, with an arbitrary old hierarchy. The budget is
for full new binary subtrees absent from every old component. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

variable {A : V → VertexTree V}

theorem recourse (s : Parts p L B k) (a : selection p L B m) (b : selection p M C n)
    (y : Stable (contract p B m) (contract p C n) R)
    (u : Budget (diff B C) j) (w : Budget (inside (contract p C n) R) i) :
    Budget (diff (contract p B m) (contract p C n)) (j+i) := by
  apply (u.union w).sub (Nat.le_refl _)
  rintro t ⟨⟨x,g⟩,no⟩
  rcases rise b g with h|eq
  · exact .inl ⟨h,fun q => no (kept_below s a q)⟩
  by_cases r : R x
  · exact .inr ⟨_,r,eq.symm⟩
  exact (no ⟨x,by rw [y _ r]; exact g⟩).elim

theorem propagate (nd : L.Nodup) (nd' : M.Nodup) {l : Nat} (r : Run p L B l A)
    (h : Compare p K e R L M B C k) (q : Budget (inside C R) i) (v : Budget (diff B C) j) :
    ∃ D, Run p M C l D ∧ Budget (diff A D) (j+l*(i+8*l)) := by
  induction r generalizing C R k i j with
  | stop =>
    exact ⟨_,.stop _,v.sub (Nat.le_add_right _ _) (fun _ t => t)⟩
  | @more B A l m a _ ih =>
    obtain ⟨n,S,b,y,w⟩ := double h nd nd' a q
    have cost := recourse h.old.parts a.toMatching b.toMatching y.agree v w
    obtain ⟨D,t,g⟩ := ih y w cost
    refine ⟨D,.more b t,g.sub ?_ (fun _ z => z)⟩
    rw [Nat.succ_mul l,show i+8*(l+1)=i+8+8*l by omega]
    omega

def toll (N : Nat) := rounds N * (2+8*rounds N)

omit [DecidableEq V] in
theorem self (B : V → VertexTree V) : Budget (diff B B) 0 :=
  ⟨[],Nat.le_refl _,fun _ u => (u.2 u.1).elim⟩

theorem edit (P : Pool p K U) (t : e ∈ K) (old : Version K e L) (new : Version K e M)
    (nd : L.Nodup) (nd' : M.Nodup) (r : History p L U.length B) :
    ∃ C, History p M U.length C ∧ Budget (diff B C) (toll U.length) := by
  have z : Closed (Base V) (meets p e) := by
    intro x y u
    rw [VertexTree.leaf.inj u]
    exact id
  have h : Compare p K e (meets p e) L M (Base V) (Base V) 0 :=
    ⟨at_ends P t,⟨old,base _ _,z⟩,⟨new,base _ _,z⟩,fun _ _ => rfl⟩
  obtain ⟨C,l,g⟩ := propagate nd nd' r h (first_count _ _ _) (self _)
  rw [Nat.zero_add] at g
  exact ⟨_,l,g⟩

theorem initial (P : Pool p L U) :
    ∃ B, History p L U.length B ∧ Forest p L U B := by
  obtain ⟨B,h⟩ := start p L (Base V) (rounds U.length)
  exact ⟨_,h,roots P h⟩

end Reach.Pairs
