module
public import Reach.Four

@[expose] public section

/-! A minimum separating partition subject to some fixed equalities
has fewer than four transitions on every facial walk. -/
namespace Reach.Words
open Flux
variable {E V : Type} {p : Ends V E} {L : List E} {W : List (List E)}
    {a b : V} {s t z : Signal E}

def under (L : List E) (t s : Signal E) := ∀ e, e ∈ L → t e = true → s e = true

theorem under.chain (a : under L t s) (b : under L s z) : under L t z :=
  fun e m k => b e m (a e m k)

theorem under.off (a : under L t s) {e : E} (k : e ∈ L) (m : s e = false) :
    t e = false := by
  have n : ¬t e = true := fun h => by rw [a _ k h] at m; contradiction
  simpa using n

theorem under.add (a : under L t s) : under L (plus s t) s := by
  intro e m k
  by_cases h : s e = true
  · exact h
  · have f : s e = false := by simpa using h
    simp [plus,f,a.off m f] at k

theorem strict [DecidableEq E] (nd : L.Nodup) (sub : under L t s)
    {e : E} (m : e ∈ L.filter s) (skip : t e = false) :
    (L.filter t).length < (L.filter s).length := by
  have subset : L.filter t ⊆ (L.filter s).erase e := by
    intro x k
    obtain ⟨h,b⟩ := List.mem_filter.mp k
    have neq : x ≠ e := fun eq => by rw [eq,skip] at b; contradiction
    exact (List.mem_erase_of_ne neq).mpr (List.mem_filter.mpr ⟨h,sub _ h b⟩)
  have p := Same.smaller (nd.filter t) subset
  rw [List.length_erase_of_mem m] at p
  have z := List.length_pos_of_mem m
  omega

def separates (p : Ends V E) (L : List E) (s : Signal E) (a b : V) (g : Signal V) :=
  g a ≠ g b ∧ under L (delta p g) s

theorem minimal_cut (p : Ends V E) (L : List E) (c : Signal V) (diff : c a ≠ c b) :
    ∃ g, separates p L (delta p c) a b g ∧
      ∀ h, separates p L (delta p c) a b h →
        (L.filter (delta p g)).length ≤ (L.filter (delta p h)).length := by
  let goal (n : Nat) := ∃ g, separates p L (delta p c) a b g ∧
      (L.filter (delta p g)).length = n
  have witness : goal (L.filter (delta p c)).length :=
    ⟨c,⟨diff,fun _ _ k => k⟩,rfl⟩
  obtain ⟨l,⟨g,ok,rfl⟩,least⟩ := Gap.min_witness goal _ witness
  exact ⟨g,ok,fun h t => least _ ⟨h,t,rfl⟩⟩

theorem transition_bound [DecidableEq E] (nd : L.Nodup) (g : Map p L W) (c : Signal V)
    (diff : c a ≠ c b) :
    ∃ f, separates p L (delta p c) a b f ∧
      ∀ w, w ∈ W → (w.filter (delta p f)).length < 4 := by
  obtain ⟨f,ok,least⟩ := minimal_cut p L c diff
  refine ⟨f,ok,?_⟩
  intro w m
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨t,balanced,sub,⟨x,u,yes⟩,⟨y,v,no⟩⟩ :=
    four nd g.twice (g.vanish f) m bad
  obtain ⟨h,k⟩ := g.switches _ balanced
  have underF : under L (delta p h) (delta p f) := by
    intro e z bit
    rw [← k _ z] at bit
    exact (List.mem_filter.mp (sub _ bit)).2
  by_cases cut : h a = h b
  · have ne : plus f h a ≠ plus f h b := by
      have d := ok.1
      simp [plus,cut,d]
    have small : under L (delta p (plus f h)) (delta p f) := by
      rw [delta_plus]; exact underF.add
    have step := least (plus f h) ⟨ne,small.chain ok.2⟩
    refine Nat.not_lt.mpr step (strict nd small u ?_)
    obtain ⟨used,bit⟩ := List.mem_filter.mp u
    rw [delta_plus,plus,bit,← k _ used,yes]
    rfl
  · have step := least h ⟨cut,underF.chain ok.2⟩
    exact Nat.not_lt.mpr step (strict nd underF v ((k _ (List.mem_filter.mp v).1).symm.trans no))

end Reach.Words
