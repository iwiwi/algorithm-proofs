module
public import Reach.Brush

@[expose] public section

/-! Claims may be witnessed by a pending label. Such a witness
survives a pop, possibly replaced by an earlier owner. -/
namespace Reach.Brush
open Search
variable {V : Type} [DecidableEq V] {U : List V} {adj : V → List V}
  {starts L : List (Nat × V)} {i j k : Nat} {x y : V}
variable {s : Stack V} {f : V → Option Nat} {t : Nat}

def held (s : Stack V) (i : Nat) (x : V) :=
  s.owner x = some i ∨ (i,x) ∈ s.pending

def soon (s : Stack V) (i : Nat) (x : V) :=
  ∃ j, j ≤ i ∧ held s j x

def leads (E : Rel V) (starts : List (Nat × V)) (i : Nat) (x : V) :=
  ∃ v, (i,v) ∈ starts ∧ Path E v x

def ordered (L : List (Nat × V)) := L.Pairwise (fun a b => a.1 ≤ b.1)

structure Valid (adj : V → List V) (starts : List (Nat × V)) (s : Stack V) : Prop where
  order : ordered s.pending
  old : ∀ i x j y, s.owner x = some i → (j,y) ∈ s.pending → i ≤ j
  claims : ∀ i x, held s i x → leads (edge adj) starts i x
  entry : ∀ i x, (i,x) ∈ starts → soon s i x
  border : ∀ i x y, s.owner x = some i → edge adj x y → soon s i y

omit [DecidableEq V] in
theorem begin_run (adj : V → List V) (g : ordered starts) : Valid adj starts (initial starts) :=
  ⟨g,by simp [initial],by
    rintro i x (h|u)
    · contradiction
    exact ⟨_,u,.nil⟩,fun i x h => ⟨i,Nat.le_refl _,.inr h⟩,by simp [initial]⟩

omit [DecidableEq V] in
theorem sorted_after (g : ordered ((i,x)::L)) (vs : List V) :
    ordered (vs.map (fun v => (i,v)) ++ L) := by
  obtain ⟨q,o⟩ := List.pairwise_cons.mp g
  refine List.pairwise_append.mpr ⟨?_,o,?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall (by simp)
  intro a u b v
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  exact q b v

theorem kept (g : Valid adj starts s) (b : soon s i x) :
    soon (step adj s) i x := by
  obtain ⟨j,m,h⟩ := b
  rcases s with ⟨(_|⟨⟨k,y⟩,L⟩),f,t⟩
  · exact ⟨j,m,h⟩
  change f x = some j ∨ (j,x) ∈ (k,y)::L at h
  cases o : f y with
  | some p =>
    rcases h with h|h
    · exact ⟨j,m,.inl (by simp [step,o,h])⟩
    rcases List.mem_cons.mp h with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨p,Nat.le_trans (g.old _ _ _ _ o (.head _)) m,.inl (by simp [step,o])⟩
    exact ⟨j,m,.inr (by simp [step,o,e])⟩
  | none =>
    refine ⟨j,m,?_⟩
    rcases h with h|h
    · have ne : x ≠ y := by rintro rfl; rw [o] at h; contradiction
      exact .inl (by simp [step,o,paint,ne,h])
    rcases List.mem_cons.mp h with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact .inl (by simp [step,o,paint])
    exact .inr (by simp [step,o,e])

end Reach.Brush
