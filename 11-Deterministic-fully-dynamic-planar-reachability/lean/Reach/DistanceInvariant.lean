module
public import Reach.DistanceRun

@[expose] public section

/-! A ticket has a genuine predecessor and a bounded price. A discovered label discharges any more costly tickets for the same vertex. -/
namespace Reach.Distance
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {E : Wave.Arcs} {T : Tree Nat} {R L M : List Nat} {i j x y z d B : Nat}

variable {q : State}

def ticket (E : Wave.Arcs) (R : List Nat) (T : Tree Nat) (x i : Nat) :=
  (x ∈ R ∧ i = 0) ∨ ∃ y j, Wave.arc E y x ∧ T.get y = some j ∧ j+1 = i

def due (q : State) (x k : Nat) :=
  (∃ j, q.1.get x = some j ∧ j ≤ k) ∨
  (x ∈ q.2.2.1 ∧ q.2.1 ≤ k) ∨ (x ∈ q.2.2.2 ∧ q.2.1+1 ≤ k)

structure Sound (E : Wave.Arcs) (R : List Nat) (q : State) : Prop where
  past : ∀ x j, q.1.get x = some j → ticket E R q.1 x j ∧ j ≤ q.2.1
  queue : ∀ x ∈ q.2.2.1, ticket E R q.1 x q.2.1
  later : ∀ x ∈ q.2.2.2, ticket E R q.1 x (q.2.1+1)
  roots : ∀ x ∈ R, due q x 0
  edges : ∀ x y j, q.1.get x = some j → Wave.arc E x y → due q y (j+1)

theorem ready (E : Wave.Arcs) (R : List Nat) : Sound E R (fresh R) := by
  refine ⟨?_,fun _ m => .inl ⟨m,rfl⟩,by simp [fresh],fun _ m => .inr (.inl ⟨m,Nat.zero_le _⟩),?_⟩
  · simp [fresh,Tree.tip_get]
  simp [fresh,Tree.tip_get]

theorem Sound.move (s : Sound E R (T,i,[],M)) : Sound E R (T,i+1,M,[]) := by
  have w {x j} (p : due (T,i,[],M) x j) : due (T,i+1,M,[]) x j := by
    rcases p with p|⟨p,_⟩|p
    · exact .inl p
    · cases p
    exact .inr (.inl p)
  exact ⟨fun _ _ p => ⟨(s.past _ _ p).1,Nat.le_succ_of_le (s.past _ _ p).2⟩,s.later,by simp,
    fun _ m => w (s.roots _ m),fun _ _ _ h a => w (s.edges _ _ _ h a)⟩

theorem Sound.repeat (s : Sound E R (T,i,x::L,M)) (e : (T.get x).isSome = true) :
    Sound E R (T,i,L,M) := by
  obtain ⟨j,h⟩ := Option.isSome_iff_exists.mp e
  have w {y k} (p : due (T,i,x::L,M) y k) : due (T,i,L,M) y k := by
    rcases p with p|⟨p,l⟩|p
    · exact .inl p
    · rcases List.mem_cons.mp p with rfl|p
      · exact .inl ⟨_,h,Nat.le_trans (s.past _ _ h).2 l⟩
      exact .inr (.inl ⟨p,l⟩)
    exact .inr (.inr p)
  exact ⟨s.past,fun y m => s.queue y (.tail _ m),s.later,fun _ m => w (s.roots _ m),
    fun _ _ _ h a => w (s.edges _ _ _ h a)⟩

end Reach.Distance
