module
public import Reach.DistanceDiscover

@[expose] public section

/-! Every discovered neighbor has a price at most one larger. Every positive label is justified by a predecessor. -/
namespace Reach.Distance
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {E : Wave.Arcs} {T : Tree Nat} {R L M : List Nat} {i j x y z d B : Nat}

theorem Sound.endState {q : State} (s : Sound E R q) :
    ∃ i, Sound E R (run E q,i,[],[]) := by
  rw [run]
  split
  · exact s.step.endState
  rename_i n
  obtain ⟨T,i,L,M⟩ := q
  simp [loop] at n
  rw [n.1,n.2] at s
  exact ⟨_,s⟩
termination_by rank E q
decreasing_by exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) (decreases E q (by assumption))

def reached (T : Tree Nat) (x : Nat) := ∃ j, T.get x = some j

theorem value (p : reached T x) : T.get x = some (level T x) := by
  obtain ⟨j,e⟩ := p
  simp [level,e]

theorem finite_due (t : due (T,i,[],[]) x d) : reached T x ∧ level T x ≤ d := by
  rcases t with ⟨j,h,u⟩|⟨p,_⟩|⟨p,_⟩
  · exact ⟨⟨_,h⟩,by simpa [level,h] using u⟩
  · cases p
  cases p

theorem root (E : Wave.Arcs) (h : x ∈ R) :
    reached (bfs E R) x ∧ level (bfs E R) x = 0 := by
  obtain ⟨_,s⟩ := (ready E R).endState
  obtain ⟨a,b⟩ := finite_due (s.roots _ h)
  exact ⟨a,Nat.eq_zero_of_le_zero b⟩

theorem follows (h : reached (bfs E R) x) (k : Wave.arc E x y) :
    reached (bfs E R) y ∧ level (bfs E R) y ≤ level (bfs E R) x+1 := by
  obtain ⟨_,s⟩ := (ready E R).endState
  exact finite_due (s.edges _ _ _ (value h) k)

theorem walk (h : x ∈ R) (p : Path (Wave.arc E) x y) : reached (bfs E R) y := by
  induction p with
  | nil => exact (root E h).1
  | step _ e ih => exact (follows ih e).1

theorem origin (h : reached (bfs E R) x) :
    (x ∈ R ∧ level (bfs E R) x = 0) ∨
    ∃ y, Wave.arc E y x ∧ reached (bfs E R) y ∧ level (bfs E R) y + 1 = level (bfs E R) x := by
  obtain ⟨_,s⟩ := (ready E R).endState
  rcases (s.past _ _ (value h)).1 with a|⟨y,j,v,r,k⟩
  · exact .inl a
  exact .inr ⟨y,v,⟨j,r⟩,by rw [show level (bfs E R) y = j by simp [level,bfs,r]]; exact k⟩

theorem starts (h : reached (bfs E R) x) (k : level (bfs E R) x = 0) : x ∈ R := by
  rcases origin h with ⟨p,_⟩|⟨_,_,_,g⟩
  · exact p
  omega

end Reach.Distance
