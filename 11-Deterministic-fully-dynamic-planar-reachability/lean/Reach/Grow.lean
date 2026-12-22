module
public import Reach.Peel
public import Reach.Subsequence

@[expose] public section

/-! Building a leaf elimination order for a tree spanning a finite
connected multigraph, with the exact vertex-minus-one count. -/
namespace Reach.Flux
variable {X E : Type} {p : Ends X E} {L : List E}

def whole (p : Ends X E) (L : List E) := links p (fun e => e ∈ L)
def Full (p : Ends X E) (L : List E) := ∀ a b, Path (whole p L) a b

structure Universe (U : List X) : Prop where
  unique : U.Nodup
  all : ∀ x, x ∈ U
  root : ∃ x, x ∈ U

theorem take_labels [DecidableEq E] {T : List E} (nd : T.Nodup)
    (sub : T ⊆ L) : ∃ B, L.Perm (T++B) := by
  induction T generalizing L with
  | nil => exact ⟨L,List.Perm.refl _⟩
  | cons e l ih =>
    obtain ⟨ne,unique⟩ := List.nodup_cons.mp nd
    have m : e ∈ L := sub (.head _)
    have rest : l ⊆ L.erase e := by
      intro f k
      have diff : f ≠ e := fun eq => ne (eq ▸ k)
      exact (List.mem_erase_of_ne diff).mpr (sub (.tail _ k))
    obtain ⟨b,perm⟩ := ih unique rest
    exact ⟨b,(List.perm_cons_erase m).trans (perm.cons _)⟩

theorem exact_list [DecidableEq E] {T : List E} (nd : T.Nodup)
    (sub : T ⊆ L) (eq : T.length = L.length) : L.Perm T := by
  obtain ⟨B,k⟩ := take_labels nd sub
  have h := k.length_eq
  rw [List.length_append] at h
  have z := List.eq_nil_of_length_eq_zero (show B.length = 0 by omega)
  simpa [z] using k

theorem leave {S : PredV X} {x y : X} (sx : S x) (ny : ¬S y) (r : Path (whole p L) x y) :
    ∃ e a b, e ∈ L ∧ joins p e a b ∧ S a ∧ ¬S b := by
  induction r with
  | nil => exact False.elim (ny sx)
  | @step a b _ h ih =>
    by_cases prev : S a
    · obtain ⟨e,m,k⟩ := h
      exact ⟨e,a,b,m,k,prev,ny⟩
    · exact ih prev

variable [DecidableEq X] {U : List X}

theorem grow (a : Universe U) (all : Full p L) (R : List X) (C : Choices X E)
    (nonempty : ∃ x, x ∈ R) (nd : R.Nodup) (o : Order p C)
    (kept : names C ⊆ L)
    (locality : ∀ e, e ∈ names C → ∀ v, meets p e v → v ∈ R)
    (count : (names C).length+1 = R.length) :
    ∃ T, Order p T ∧ names T ⊆ L ∧ (names T).length+1 = U.length := by
  have cap : R.length ≤ U.length := Same.smaller nd (fun x _ => a.all x)
  by_cases done : R.length = U.length
  · exact ⟨C,o,kept,count.trans done⟩
  have missing : ∃ y, y ∉ R := by
    by_cases h : ∃ y, y ∉ R
    · exact h
    · have v : U ⊆ R := fun y _ => Classical.byContradiction fun k => h ⟨y,k⟩
      have := Same.smaller a.unique v
      omega
  obtain ⟨x,m⟩ := nonempty
  obtain ⟨y,t⟩ := missing
  obtain ⟨e,u,v,edge,pair,used,new⟩ := leave (S := fun z => z ∈ R) m t (all x y)
  have neq : v ≠ u := fun eq => new (eq.symm ▸ used)
  have leaf : column p e v = true := by
    rcases pair with k|k <;> simp [column,plus,unit,k,neq]
  have miss : ∀ f, f ∈ names C → ¬meets p f v :=
    fun f mem z => new (locality f mem _ z)
  have fresh : e ∉ names C := by
    intro j
    apply miss e j
    rcases pair with k|k <;> simp [meets,k]
  refine grow a all (v::R) ((e,v)::C) ⟨v,.head _⟩
    (List.nodup_cons.mpr ⟨new,nd⟩) (.cons fresh leaf miss o) ?_ ?_ ?_
  · intro f h
    rcases List.mem_cons.mp h with rfl|h
    · exact edge
    · exact kept h
  · intro f h z site
    rcases List.mem_cons.mp h with rfl|h
    · unfold meets at site
      rcases pair with k|k <;> rw [k] at site <;> rcases site with rfl|rfl <;>
        first | exact List.Mem.head _ | exact List.Mem.tail _ used
    · exact .tail _ (locality _ h _ site)
  · rw [names_cons,List.length_cons,List.length_cons,count]
termination_by U.length - R.length
decreasing_by rw [List.length_cons]; omega

theorem tree (a : Universe U) (all : Full p L) :
    ∃ T, Order p T ∧ names T ⊆ L ∧ (names T).length+1 = U.length := by
  obtain ⟨x,_⟩ := a.root
  exact grow a all [x] [] ⟨x,.head _⟩ (by simp) .nil (by simp [names])
     (by simp [names]) rfl

end Reach.Flux
