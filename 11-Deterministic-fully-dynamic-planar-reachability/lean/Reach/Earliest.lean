module
public import Reach.Created

@[expose] public section

/-! Exact minima, including absent vertices. The charged units
are stack pops and adjacency entries scanned. -/
namespace Reach.Brush
open Search
variable {V : Type} [DecidableEq V] {U : List V} {adj : V → List V}
  {starts L : List (Nat × V)} {i j k : Nat} {x y : V}
variable {s : Stack V}

def First (E : Rel V) (starts : List (Nat × V)) (owner : V → Option Nat) : Prop :=
  (∀ x i, owner x = some i → leads E starts i x) ∧
  (∀ x i, leads E starts i x → ∃ j, j ≤ i ∧ owner x = some j)

theorem finished (all : ∀ v, adj v ≠ [] → v ∈ U) (g : Valid adj starts s)
    (z : energy adj U (forget s) ≤ k) :
    let r := drive adj k s
    r.pending = [] ∧ Valid adj starts r ∧
    r.spent ≤ energy adj U (forget s) + s.spent := by
  induction k generalizing s with
  | zero =>
    simp only [energy,forget,List.length_map] at z
    exact ⟨List.length_eq_zero_iff.mp (by rw [drive]; omega),g,Nat.le_add_left _ _⟩
  | succ k ih =>
    obtain ⟨q,m⟩ := budget all s
    rw [drive]
    split
    · rename_i t; exact ⟨t,g,Nat.le_add_left _ _⟩
    rename_i p r e
    have := m (by rw [e]; simp)
    obtain ⟨l,v,t⟩ := ih g.progress (by omega)
    exact ⟨l,v,Nat.le_trans t q⟩

omit [DecidableEq V] in
theorem first (g : Valid adj starts s) (endq : s.pending = []) :
    First (edge adj) starts s.owner := by
  have done (v i) (q : soon s i v) : ∃ j, j ≤ i ∧ s.owner v = some j := by
    obtain ⟨j,d,u⟩ := q
    exact ⟨j,d,u.resolve_right (by rw [endq]; simp)⟩
  refine ⟨fun _ _ u => g.claims _ _ (.inl u),?_⟩
  rintro x i ⟨v,m,p⟩
  induction p with
  | nil => exact done _ _ (g.entry _ _ m)
  | step _ e ih =>
    obtain ⟨j,b,t⟩ := ih
    obtain ⟨k,f,w⟩ := done _ _ (g.border _ _ _ t e)
    exact ⟨k,Nat.le_trans f b,w⟩

theorem correct (all : ∀ v, adj v ≠ [] → v ∈ U)
    (cost : left adj (fun _ => false) U = k) (g : ordered starts) :
    let r := run adj k starts
    r.spent ≤ starts.length + 2*k ∧ First (edge adj) starts r.owner := by
  have e : energy adj U (forget (initial starts)) = starts.length + 2*k := by
    simp [energy,forget,initial,cost]
  obtain ⟨z,w,t⟩ := finished all (begin_run adj g) (Nat.le_of_eq e)
  rw [e] at t
  exact ⟨t,first w z⟩

omit [DecidableEq V] in
theorem First.exact {E : Rel V} {f : V → Option Nat} (q : First E starts f) :
    f x = some i ↔ leads E starts i x ∧ ∀ j, leads E starts j x → i ≤ j := by
  constructor
  · intro h
    refine ⟨q.1 _ _ h,?_⟩
    intro j e
    obtain ⟨_,r,t⟩ := q.2 _ _ e
    exact Option.some.inj (t.symm.trans h) ▸ r
  rintro ⟨p,m⟩
  obtain ⟨j,b,t⟩ := q.2 _ _ p
  exact Nat.le_antisymm b (m j (q.1 _ _ t)) ▸ t

end Reach.Brush
