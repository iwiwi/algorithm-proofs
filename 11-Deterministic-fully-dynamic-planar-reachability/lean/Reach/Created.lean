module
public import Reach.Ownership

@[expose] public section

/-! One step of a priority traversal, with soundness and the
frontier obligations for all earlier sources simultaneously. -/
namespace Reach.Brush
open Search
variable {V : Type} [DecidableEq V] {U : List V} {adj : V → List V}
  {starts L : List (Nat × V)} {i j k : Nat} {x y : V}
variable {s : Stack V} {f : V → Option Nat} {t : Nat}

theorem Valid.progress (g : Valid adj starts s) : Valid adj starts (step adj s) := by
  have entry := fun i x m => kept g (g.entry i x m)
  have sides := fun i x y h e => kept g (g.border i x y h e)
  rcases s with ⟨(_|⟨⟨k,y⟩,L⟩),f,t⟩
  · exact g
  have ord := List.pairwise_cons.mp g.order
  have u := g.claims k y (.inr (.head _))
  cases o : f y with
  | some p =>
    simp only [step,o] at sides entry ⊢
    exact ⟨ord.2,fun i x j v h m => g.old i x j v h (.tail _ m),
      fun i x h => g.claims i x (h.imp_right fun m => .tail _ m),entry,sides⟩
  | none =>
    simp only [step,o] at sides entry ⊢
    have paint_case (x i) (h : paint f y k x = some i) :
        (x = y ∧ i = k) ∨ f x = some i := by
      by_cases d : x = y
      · exact .inl ⟨d,by simpa [paint,d] using h.symm⟩
      exact .inr (by simpa [paint,d] using h)
    refine ⟨sorted_after g.order _,?_,?_,entry,?_⟩
    · intro i x j v a b
      have low : i ≤ k := by
        rcases paint_case x i a with ⟨_,rfl⟩|c
        · exact Nat.le_refl _
        exact g.old _ _ _ _ c (.head _)
      rcases List.mem_append.mp b with m|m
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp m
        exact (Prod.mk.inj eq).1 ▸ low
      exact Nat.le_trans low (ord.1 _ m)
    · rintro i x (h|h)
      · rcases paint_case x i h with ⟨rfl,rfl⟩|q
        · exact u
        exact g.claims _ _ (.inl q)
      rcases List.mem_append.mp h with m|m
      · obtain ⟨v,a,b⟩ := List.mem_map.mp m
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
        obtain ⟨_,w,p⟩ := u
        exact ⟨_,w,p.step a⟩
      exact g.claims _ _ (.inr (.tail _ m))
    intro i x z b e
    rcases paint_case x i b with ⟨rfl,rfl⟩|q
    · exact ⟨_,Nat.le_refl _,.inr (List.mem_append.mpr
        (.inl (List.mem_map.mpr ⟨_,e,rfl⟩)))⟩
    exact sides _ _ _ q e

end Reach.Brush
