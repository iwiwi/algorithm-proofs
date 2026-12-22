module
public import Reach.DistanceEnd

@[expose] public section

/-! The search index and the remaining work share a bounded word allowance. Each visited list is allocated from the input budget. -/
namespace Reach.Distance
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {E : Wave.Arcs} {T : Tree Nat} {R L M : List Nat} {i j x y z d B : Nat}

variable {q : State}

theorem fresh_rank (E : Wave.Arcs) (R : List Nat) :
    rank E (fresh R) ≤ 3 * (E.length+R.length)+1 := by
  have k : (Wave.active E (Tree.tip : Tree Nat)).length ≤ E.length := List.length_filter_le ..
  simp only [rank,fresh,List.length_nil]
  have t : (if R.isEmpty = true then 1 else 0) ≤ 1 := by cases R.isEmpty <;> decide
  refine Nat.add_le_add ?_ t
  omega

theorem same (E : Wave.Arcs) (q : State) :
    (step E q).2.1 ≤ q.2.1+1 := by
  obtain ⟨T,i,_|⟨x,L⟩,M⟩ := q
  · exact Nat.le_refl _
  simp [step,visit]; split <;> exact Nat.le_succ _

def validAt (B : Nat) (E : Wave.Arcs) (q : State) :=
  valid B (put q) ∧ q.2.1 + rank E q < B

theorem valid_move (h : 1 < B) (g : valid B (put E)) (a : validAt B E q) (m : loop q = true) :
    validAt B E (step E q) := by
  have l : (step E q).2.1 + rank E (step E q) < B := by
    have := decreases E q m
    have := same E q
    have := a.2
    omega
  refine ⟨?_,l⟩
  obtain ⟨T,i,_|⟨x,L⟩,M⟩ := q
  · exact ⟨a.1.1,Nat.lt_of_le_of_lt (Nat.le_add_right ..) l,a.1.2.2.2,(valid_list h).mpr (by simp [step])⟩
  have t : valid B (put T) := a.1.1
  have j : i < B := a.1.2.1
  have z : x < B := a.1.2.2.1.2.1
  have p : valid B (put L) := a.1.2.2.1.2.2
  have w : valid B (put M) := a.1.2.2.2
  change valid B (put (visit E T i x L M))
  unfold visit; split
  · exact ⟨t,j,p,w⟩
  refine ⟨Tree.copies_save h t ⟨z,j⟩,j,p,(valid_list h).mpr ?_⟩
  intro y u
  rcases List.mem_append.mp u with b|b
  · exact ((valid_list h).mp g _ (bucket_mem.mp b)).2
  exact (valid_list h).mp w y b

end Reach.Distance
