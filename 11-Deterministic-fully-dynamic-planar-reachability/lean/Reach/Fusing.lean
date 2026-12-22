module
public import Reach.QuotientTree

@[expose] public section

/-! Pairing two blocks removes the joining edge from both exit
lists. This bounds external degree even without using acyclicity. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}

def sideBySide (B : V → VertexTree V) (x y : V) (v : V) :=
  cell B x v || cell B y v

def pair (B : V → VertexTree V) (x y : V) : VertexTree V :=
  .fork (sideBySide B x y) (fun b => if b then B y else B x)

omit [DecidableEq V] in
theorem less_one (h : e ∈ L) : Budget (fun f => f ∈ L ∧ f ≠ e) (L.length-1) := by
  classical
  exact ⟨L.erase e,Nat.le_of_eq (List.length_erase_of_mem h),fun f q => (List.mem_erase_of_ne q.2).mpr q.1⟩

theorem pair_sparse (s : Parts p L B k) (z : e ∈ live p L B)
    (j : joins p e x y) (d : qdeg p L B (rep B x) + qdeg p L B (rep B y) ≤ 4) :
    sparse p (member L) (sideBySide B x y) := by
  have mx : e ∈ exits p L B x := (star_mem _ _ _ _).mpr ⟨z,by
    rcases j with u|u <;> simp [meets,qends,relabel,u]⟩
  have my : e ∈ exits p L B y := (star_mem _ _ _ _).mpr ⟨z,by
    rcases j with u|u <;> simp [meets,qends,relabel,u]⟩
  apply ((less_one mx).union (less_one my)).sub
  · change (exits p L B x).length + (exits p L B y).length ≤ 4 at d
    have := List.length_pos_of_mem mx
    have := List.length_pos_of_mem my
    omega
  rintro f ⟨m,q⟩
  have ne : f ≠ e := by
    rintro rfl
    rcases j with u|u <;> simp [cut,u,sideBySide,s.inside] at q
  rw [in_exits s,in_exits s]
  unfold cut sideBySide at *
  grind

theorem pair_span (s : Parts p L B k) (z : e ∈ live p L B)
    (j : joins p e x y) : span p L (sideBySide B x y) := by
  let a := sideBySide B x y
  let R := links p (active p (member L) a)
  have take (v w : V) (l : ∀ q, cell B v q = true → a q = true) (u : cell B v w = true) :
      Path R v w := by
    apply (s.conn v _ _ (s.inside _) u).expand
    rintro _ _ ⟨f,⟨g,r⟩,t⟩
    obtain ⟨r,h⟩ := Bool.and_eq_true_iff.mp r
    exact .edge ⟨_,⟨g,Bool.and_eq_true_iff.mpr ⟨l _ r,l _ h⟩⟩,t⟩
  have xy : Path R x y := by
    refine .edge ⟨e,⟨(in_live.mp z).1,?_⟩,j⟩
    rcases j with u|u <;> simp [internal,u,a,sideBySide,s.inside]
  have fromX (w : V) (g : a w = true) : Path R x w := by
    rcases Bool.or_eq_true_iff.mp g with l|r
    · exact take _ _ (fun _ h => Bool.or_eq_true_iff.mpr (.inl h)) l
    exact xy.trans (take _ _ (fun _ h => Bool.or_eq_true_iff.mpr (.inr h)) r)
  exact fun v w h g => (reverse (fromX v h)).trans (fromX w g)

theorem pair_valid (s : Parts p L B k) (z : e ∈ live p L B) (j : joins p e x y)
    (d : qdeg p L B (rep B x) + qdeg p L B (rep B y) ≤ 4) :
    (pair B x y).valid p (member L) := by
  have ne : rep B x ≠ rep B y := by
    have h := (in_live.mp z).2
    rcases j with u|u <;> rw [u] at h
    · exact h
    exact Ne.symm h
  rw [pair,VertexTree.valid]
  refine ⟨⟨?_,?_,⟨e,x,y,j,s.inside _,s.inside _⟩⟩,pair_sparse s z j d,?_⟩
  · intro v
    simp [sideBySide,cell,Bool.exists_bool]
  · intro i l v r h
    cases i <;> cases l
    · rfl
    · exact (ne ((s.mark.mp r).trans (s.mark.mp h).symm)).elim
    · exact (ne ((s.mark.mp h).trans (s.mark.mp r).symm)).elim
    rfl
  intro i; cases i <;> exact s.valid _

end Reach.Pairs
