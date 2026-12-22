module
public import Reach.DynamicTree

@[expose] public section

/-! Handle a change of one edge in each direction. Removing the
obsolete edge first keeps the intermediate forest subcubic. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

theorem cut_or_link (P : Pool p K U) (nd : L.Nodup) (nd' : M.Nodup)
    (old : L ⊆ K) (new : M ⊆ K) (cost : Budget (fun f => f ∈ K ∧ (f ∉ L ∨ f ∉ M)) 1)
    (r : History p L U.length B) :
    ∃ C, History p M U.length C ∧ Budget (diff B C) (toll U.length) := by
  by_cases c : ∃ e, e ∈ K
  · obtain ⟨g,a⟩ := c
    have pick : ∃ e, e ∈ K ∧ ∀ f, f ∈ K → f ≠ e → (f ∈ L ∧ f ∈ M) := by
      by_cases d : ∃ e, e ∈ K ∧ (e ∉ L ∨ e ∉ M)
      · obtain ⟨e,w⟩ := d
        refine ⟨e,w.1,fun f t u => ?_⟩
        by_cases z : f ∈ L
        · exact ⟨z,Classical.byContradiction fun q => u (Patch.only cost w ⟨t,.inr q⟩)⟩
        exact (u (Patch.only cost w ⟨t,.inl z⟩)).elim
      exact ⟨g,a,fun f q _ =>
        ⟨Classical.byContradiction fun l => d ⟨_,q,.inl l⟩,
         Classical.byContradiction fun l => d ⟨_,q,.inr l⟩⟩⟩
    obtain ⟨e,l,q⟩ := pick
    exact edit P l ⟨old,fun f a d => (q f a d).1⟩ ⟨new,fun f a d => (q f a d).2⟩ nd nd' r
  have z : L = [] := by
    cases L with
    | nil => rfl
    | cons => exact (c ⟨_,old (.head _)⟩).elim
  have u : M = [] := by
    cases M with
    | nil => rfl
    | cons => exact (c ⟨_,new (.head _)⟩).elim
  subst L M
  exact ⟨_,r,(self _).sub (Nat.zero_le _) (fun _ g => g)⟩

theorem swap (P : Pool p L U) (Q : Pool p M U)
    (less : Budget (fun f => f ∈ L ∧ f ∉ M) 1)
    (more : Budget (fun f => f ∈ M ∧ f ∉ L) 1)
    (r : History p L U.length B) :
    ∃ C, History p M U.length C ∧ Budget (diff B C) (2*toll U.length) := by
  classical
  let K := L.filter (fun e => decide (e ∈ M))
  have shared (e) : e ∈ K ↔ e ∈ L ∧ e ∈ M := by simp [K]
  have nd : K.Nodup := P.once.filter _
  have l : K ⊆ L := fun {_} g => ((shared _).mp g).1
  have m : K ⊆ M := fun {_} g => ((shared _).mp g).2
  have o : Budget (fun f => f ∈ L ∧ (f ∉ L ∨ f ∉ K)) 1 :=
    less.sub (Nat.le_refl _) (fun f u => ⟨u.1,fun b =>
      (u.2.resolve_left (fun z => z u.1)) ((shared _).mpr ⟨u.1,b⟩)⟩)
  have n : Budget (fun f => f ∈ M ∧ (f ∉ K ∨ f ∉ M)) 1 :=
    more.sub (Nat.le_refl _) (fun f u => ⟨u.1,fun b =>
      (u.2.resolve_right (fun z => z u.1)) ((shared _).mpr ⟨b,u.1⟩)⟩)
  obtain ⟨A,a,h⟩ := cut_or_link P P.once nd (fun {_} u => u) l o r
  obtain ⟨C,b,g⟩ := cut_or_link Q nd Q.once m (fun {_} u => u) n a
  exact ⟨_,b,by rw [Nat.two_mul]; exact chain h g⟩

end Reach.Pairs
