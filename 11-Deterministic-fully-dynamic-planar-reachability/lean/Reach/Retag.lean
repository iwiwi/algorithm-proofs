module
public import Reach.MirrorLeg

@[expose] public section

/-! Install chosen list starts, retaining the identity of each occupied
hole. Faces absent from the new labels of marks remain unoccupied. -/
namespace Reach.Tape
open Flux
variable {X F K E : Type} {tag : X → F} {tag' : X → K} {f : Bool → F}
    {two b : Bool} {extra : List F} {seq : F → List X} {hop g : X → X} {W : List K}

theorem assign_names [DecidableEq K] (h : Universe W) (n : Names tag f two extra)
    (eq : ∀ x y, tag' x = tag' y ↔ tag x = tag y) :
    ∃ f' z, Names tag' f' two z ∧ ∀ i x, tag' x = f' i ↔ tag x = f i := by
  classical
  obtain ⟨root,_⟩ := h.root
  have pick (i : Bool) : ∃ j, ∀ x, tag' x = j ↔ tag x = f i := by
    by_cases marked : ∃ x, tag x = f i
    · obtain ⟨y,m⟩ := marked
      exact ⟨tag' y,fun x => by rw [eq, m]⟩
    · have empty (x : X) : False := by
        cases e : two
        · have q := n.one e
          have step := n.cover x
          cases i <;> rw [q] at step <;> exact marked ⟨x,by simp_all⟩
        · exact marked (n.pair e i)
      exact ⟨root,fun x => (empty x).elim⟩
  cases e : two
  · obtain ⟨j,k⟩ := pick false
    have all (x : X) : tag x = f false := (n.cover x).elim id (fun t => t.trans (n.one e))
    exact ⟨fun _ => j,W,⟨fun x => .inl ((k x).mpr (all x)),fun _ => rfl,
      fun w => (nomatch w),fun w => (nomatch w),fun w => (nomatch w),fun _ => h⟩,fun i x => by cases i <;> simp [k,n.one e]⟩
  · let f' := fun i => Classical.choose (pick i)
    have k : ∀ i x, tag' x = f' i ↔ tag x = f i := fun i => Classical.choose_spec (pick i)
    have ne : f' false ≠ f' true := by
      intro t
      obtain ⟨x,a⟩ := n.pair e false
      exact n.distinct e (a.symm.trans ((k true x).mp (((k false x).mpr a).trans t)))
    obtain ⟨z,l,r⟩ := take_two h ne
    refine ⟨f',z,⟨fun x => (n.cover x).imp (k _ x).mpr (k _ x).mpr,
      fun w => (nomatch w),?_,fun _ => ne,?_,fun w => (nomatch w)⟩,k⟩
    · intro _ i
      obtain ⟨x,m⟩ := n.pair e i
      exact ⟨x,(k i x).mpr m⟩
    · intro _ i; cases i
      · exact r
      · exact l

theorem assign_cycles {f' : Bool → K} (order : ∀ j, Loop hop tag j (seq j))
    (eq : ∀ x y, tag' x = tag' y ↔ tag x = tag y)
    (go : b = false → ∀ x, g x = hop x) (rev : b = true → ∀ x, g (hop x) = x)
    (k : ∀ i x, tag' x = f' i ↔ tag x = f i) :
    ∃ seq' : K → List X, (∀ j, Loop g tag' j (seq' j)) ∧
      ∀ i, seq' (f' i) = orderList b (seq (f i)) := by
  classical
  have pick (j : K) :
      ∃ l, Loop g tag' j l ∧ ∀ i, j = f' i → l = orderList b (seq (f i)) := by
    by_cases hit : ∃ x, tag' x = j
    · obtain ⟨x,rfl⟩ := hit
      refine ⟨orderList b (seq (tag x)),⟨?_,?_⟩,?_⟩
      · intro y
        rw [ordered_mem,(order _).full,eq]
      · rcases (order (tag x)).circle with m|⟨z,r⟩
        · exact False.elim (by have t := ((order _).full x).mpr rfl; simp [m] at t)
        exact .inr (recut_ring r go rev)
      · exact fun i a => by rw [(k i x).mp a]
    · refine ⟨[],⟨fun x => ⟨fun h => (nomatch h),fun h => (hit ⟨x,h⟩).elim⟩,.inl rfl⟩,?_⟩
      intro i t
      apply Eq.symm
      cases h : orderList b (seq (f i)) with
      | nil => rfl
      | cons x l =>
        have m : x ∈ orderList b (seq (f i)) := by rw [h]; simp
        exact False.elim (hit ⟨x,((k _ _).mpr (((order _).full _).mp
          (ordered_mem.mp m))).trans t.symm⟩)
  exact ⟨fun j => Classical.choose (pick j),fun j => (Classical.choose_spec (pick j)).1,
    fun i => (Classical.choose_spec (pick (f' i))).2 i rfl⟩

end Reach.Tape
