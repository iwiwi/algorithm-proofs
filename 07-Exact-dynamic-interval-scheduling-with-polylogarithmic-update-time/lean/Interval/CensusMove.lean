module

public import Interval.CensusPool

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

variable {x y : View τ} {n d : Nat}

/-- The new spatial record, if any, points only to old subtrees. -/
def linked (ts : List (Tree τ)) : Tree τ → Prop
  | .empty => False
  | .node _ _ l r => spatial l ++ spatial r ⊆ ts

/-- A slot transition has a common part with unchanged denotations,
and at most one new or rewritten head. We count a reservation for
the parent as a head until the corresponding child returns. -/
def Rewrite (xs ys : List (Row τ)) (k : Nat) :=
  ∃ rest old fresh, xs.Perm (old ++ rest) ∧ ys.Perm (fresh ++ rest) ∧
    fresh.length + k ≤ 1

theorem Rewrite.hold {xs ys : List (Row τ)} (h : Rewrite xs ys n) (zs : List (Row τ)) :
    Rewrite (xs++zs) (ys++zs) n := by
  obtain ⟨r,a,b,x,y,k⟩ := h
  exact ⟨r++zs,a,b,by rw [← List.append_assoc]; exact x.append_right _,
      by rw [← List.append_assoc]; exact y.append_right _,k⟩

theorem unchanged {xs ys : List (Row τ)} (h : xs.Perm ys) (p : n ≤ 1) :
    Rewrite xs ys n := ⟨ys,[],[],h,List.Perm.refl _,by simpa using p⟩

/-- No access to a new host record without a matching allocation or
the rewriting of one trie head. This is a relation on actual roots. -/
structure Move (x y : View τ) (n : Nat) : Prop where
  loans : ∀ s, Sound (x.roles++s) → Sound (y.roles++s)
  edit : ∃ z, (∀ t ∈ z, linked (rows x.forest) t) ∧
    rows y.forest ⊆ z ++ rows x.forest ∧
    z.length+(pool y.roles).length ≤ (pool x.roles).length+n ∧
    Rewrite (pool x.roles) (pool y.roles) z.length

theorem Move.hold (h : Move x y n) (a : View τ) :
    Move (x.plus a) (y.plus a) n := by
  obtain ⟨l,z,e,p,b,r⟩ := h
  refine ⟨fun s k => ?_,z,?_,?_,?_,?_⟩
  · simp only [View.plus,List.append_assoc] at *
    exact l _ k
  · intro t m
    have u := e t m
    cases t with
    | empty => exact u
    | node n a l r =>
      simp only [linked,View.plus,rows,List.flatMap_append]
      exact fun _ i => List.mem_append.mpr (.inl (u i))
  · simp only [View.plus,rows,List.flatMap_append,← List.append_assoc]
    exact fun _ m => (List.mem_append.mp m).elim
      (fun e => List.mem_append.mpr (.inl (p e))) (fun e => List.mem_append.mpr (.inr e))
  · simp only [View.plus,pool,List.flatMap_append,List.length_append] at *
    omega
  · simp only [View.plus,pool,List.flatMap_append]
    exact r.hold _

theorem Held.next (h : Held x n) (m : Move x y d) : Held y (n+d) := by
  obtain ⟨a,v,seen,c⟩ := h
  obtain ⟨l,z,_,p,b,_⟩ := m
  refine ⟨by simpa using l [] (by simpa using a),z++v,?_,?_⟩
  · exact fun _ k => (List.mem_append.mp (p k)).elim
      (fun e => List.mem_append.mpr (.inl e)) (fun e => List.mem_append.mpr (.inr (seen e)))
  · rw [List.length_append]; omega

theorem same (x : View τ) : Move x x 0 :=
  ⟨fun _ a => a,[],by simp,List.Subset.refl _,by simp,
    unchanged (List.Perm.refl _) (by simp)⟩

theorem share {xs ys : List (Tree τ)} {rs : List (Role τ)}
    (sub : rows ys ⊆ rows xs) :
    Move ⟨xs,rs⟩ ⟨ys,rs⟩ 0 :=
  ⟨fun _ a => a,[],by simp,sub,by simp,unchanged (List.Perm.refl _) (by simp)⟩

theorem fork {xs : List (Tree τ)} {rs : List (Role τ)}
    (a : Token τ) {l r : Tree τ} (sub : spatial l ++ spatial r ⊆ rows xs) :
    Move ⟨xs,rs⟩ ⟨[Tree.fork a l r],rs⟩ 1 := by
  refine ⟨fun _ h => h,[Tree.fork a l r],?_,?_,by simp [Nat.add_comm],
    unchanged (List.Perm.refl _) (by simp)⟩
  · intro t m
    rw [List.mem_singleton] at m
    subst t
    exact sub
  · simp only [rows,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Tree.fork,spatial,List.cons_append,List.nil_append]
    exact List.cons_subset_cons _ sub

end Census
end Engine
end Interval.Live
