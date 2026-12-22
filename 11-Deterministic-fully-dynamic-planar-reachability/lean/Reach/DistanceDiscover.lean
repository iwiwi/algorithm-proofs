module
public import Reach.DistanceInvariant

@[expose] public section

/-! Correctness for newly discovered vertices, including the next-level list and edges to earlier levels. -/
namespace Reach.Distance
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {E : Wave.Arcs} {T : Tree Nat} {R L M : List Nat} {i j x y z d B : Nat}

theorem saved (T : Tree Nat) (x i y j : Nat) :
    (T.save (x,i)).get y = some j ↔ (x=y ∧ i=j) ∨ (x≠y ∧ T.get y = some j) := by
  by_cases h : x=y <;> simp [Tree.save,Tree.get_set,h]

theorem Sound.discover (s : Sound E R (T,i,x::L,M)) (e : (T.get x).isSome = false) :
    Sound E R (T.save (x,i),i,L,(group E).bucket x ++ M) := by
  have up {y j} (p : T.get y = some j) : (T.save (x,i)).get y = some j := by
    apply (saved ..).mpr
    exact .inr ⟨fun h => by rw [h,p] at e; contradiction,p⟩
  have copy {y j} (h : ticket E R T y j) : ticket E R (T.save (x,i)) y j := by
    rcases h with p|⟨a,b,c,m,k⟩
    · exact .inl p
    exact .inr ⟨a,b,c,up m,k⟩
  have w {y k} (p : due (T,i,x::L,M) y k) :
      due (T.save (x,i),i,L,(group E).bucket x ++ M) y k := by
    rcases p with ⟨j,m,b⟩|⟨p,l⟩|⟨p,l⟩
    · exact .inl ⟨_,up m,b⟩
    · rcases List.mem_cons.mp p with rfl|p
      · exact .inl ⟨_,(saved ..).mpr (.inl ⟨rfl,rfl⟩),l⟩
      exact .inr (.inl ⟨p,l⟩)
    exact .inr (.inr ⟨List.mem_append.mpr (.inr p),l⟩)
  refine ⟨?_,fun _ m => copy (s.queue _ (.tail _ m)),?_,fun _ m => w (s.roots _ m),?_⟩
  · intro y j p
    rcases (saved ..).mp p with ⟨rfl,rfl⟩|⟨_,m⟩
    · exact ⟨copy (s.queue _ (.head _)),Nat.le_refl _⟩
    exact ⟨copy (s.past _ _ m).1,(s.past _ _ m).2⟩
  · intro y m
    rcases List.mem_append.mp m with u|u
    · exact .inr ⟨x,i,bucket_mem.mp u,(saved ..).mpr (.inl ⟨rfl,rfl⟩),rfl⟩
    exact copy (s.later _ u)
  intro y z j p a
  rcases (saved ..).mp p with ⟨rfl,rfl⟩|⟨_,m⟩
  · exact .inr (.inr ⟨List.mem_append.mpr (.inl (bucket_mem.mpr a)),Nat.le_refl _⟩)
  exact w (s.edges _ _ _ m a)

theorem Sound.step {q : State} (s : Sound E R q) : Sound E R (Distance.step E q) := by
  obtain ⟨T,i,_|⟨x,L⟩,M⟩ := q
  · exact s.move
  change Sound E R (visit E T i x L M)
  rw [visit]
  split
  · exact s.repeat (by assumption)
  exact s.discover (Bool.eq_false_iff.mpr (by assumption))

end Reach.Distance
