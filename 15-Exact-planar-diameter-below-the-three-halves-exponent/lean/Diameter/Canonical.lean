module

public import Diameter.Markers
public import Diameter.Voronoi

@[expose] public section

/-!
# Reference paths for the ordered-source algorithm

Incidences are named at the head. The length w e is paid on the
arc going from the opposite endpoint into the vertex of e.
The reference family in this file is used in proofs only.
-/

namespace Diameter.Multiple

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order : D → Nat} {δ : V → V → Int}
  {s x y z : V} {u v d : D}

def network (A : Layout V D) (w : D → Int) : Graph V :=
  fun x y c => ∃ e, A.End e = x ∧ A.vertex e = y ∧ w e = c

def Tight (A : Layout V D) (w : D → Int) (δ : V → V → Int) (s x : V) (e : D) :=
  A.vertex e = x ∧ δ s x = δ s (A.End e) + w e

structure Paths (A : Layout V D) (w : D → Int) (order : D → Nat) where
  pos : ∀ e, 0 < w e
  unique : ∀ d e, order d = order e → d = e
  dist : V → V → Int
  real : Realizes (network A w) dist
  tree : V → A.Tree
  root : ∀ s, (tree s).root = s
  cost : ∀ s x, x ≠ s → dist s x = dist s ((tree s).parent x) + w ((tree s).pick x)
  best : ∀ s x e, x ≠ s → Tight A w dist s x e → order ((tree s).pick x) ≤ order e

theorem reach (ok : A.Valid face) (w : D → Int) (s x : V) :
    ∃ c, Walk (network A w) s x c := by
  apply ok.link (fun y => ∃ c, Walk (network A w) s y c) _ s x ⟨0,.nil _⟩
  rintro d ⟨c,q⟩
  refine ⟨_,q.append (Walk.one ⟨A.rev d,?_,rfl,rfl⟩)⟩
  rw [Layout.End,ok.dual]

theorem optimal (ok : A.Valid face) (pos : ∀ d, 0 ≤ w d) (s x : V) :
    ∃ c, Shortest (network A w) s x c := by
  obtain ⟨_,q⟩ := reach ok w s x
  apply attains_nonnegative _ _ _ _ q
  rintro _ _ _ ⟨e,_,_,rfl⟩
  exact pos e

theorem last_tight (r : Realizes (network A w) δ) (ne : x ≠ s) :
    ∃ e, Tight A w δ s x e := by
  let pred := fun y b => y = s ∨ ∃ e, A.vertex e = y ∧ δ s (A.End e) + w e ≤ b
  have h := (r s x).1.snoc_induction (fun y b => δ s y ≤ b ∧ pred y b)
    ⟨by rw [r.self]; omega,.inl rfl⟩ (by
      rintro _ _ _ _ prev ⟨e,rfl,rfl,rfl⟩
      have l := r.walk (.one ⟨e,rfl,rfl,rfl⟩) s
      exact ⟨Int.le_trans l (Int.add_le_add_right prev.1 _),
        .inr ⟨e,rfl,Int.add_le_add_right prev.1 _⟩⟩)
  obtain ⟨e,hx,le⟩ := h.2.resolve_left ne
  exact ⟨e,hx,Int.le_antisymm (r.walk (.one ⟨e,rfl,hx,rfl⟩) s) le⟩

theorem parent_choice (ok : A.Valid face) (order : D → Nat) (r : Realizes (network A w) δ)
    (s x : V) : ∃ d, A.vertex d = x ∧
      (x ≠ s → Tight A w δ s x d ∧ ∀ e, Tight A w δ s x e → order d ≤ order e) := by
  by_cases e : x = s
  · obtain ⟨d,h⟩ := ok.stars.full x
    exact ⟨d,h,fun ne => (ne e).elim⟩
  obtain ⟨u,h⟩ := last_tight r e
  let P := fun n => ∃ d, Tight A w δ s x d ∧ order d = n
  obtain ⟨_,⟨d,t,rfl⟩,first⟩ := Planar.least_witness P ⟨u,h,rfl⟩
  exact ⟨d,t.1,fun _ => ⟨t,fun v hv => first _ ⟨v,hv,rfl⟩⟩⟩

private def height [DecidableEq V] (p : V → V) (s : V) (d : V → Nat)
    (lt : ∀ x, x ≠ s → d (p x) < d x) (x : V) : Nat :=
  if e : x = s then 0 else height p s d lt (p x) + 1
termination_by d x
decreasing_by exact lt x e

private theorem ranked (p : V → V) (s : V) (d : V → Nat)
    (lt : ∀ x, x ≠ s → d (p x) < d x) :
    ∃ h : V → Nat, h s = 0 ∧ ∀ x, x ≠ s → h x = h (p x) + 1 := by
  classical
  exact ⟨height p s d lt,by rw [height]; simp,fun x ne => by rw [height]; simp [ne]⟩

theorem paths_exist (ok : A.Valid face) (pos : ∀ e, 0 < w e)
    (unique : ∀ d e, order d = order e → d = e)
    (r : Realizes (network A w) δ) :
    ∃ P : Paths A w order, P.dist = δ := by
  classical
  let pick := fun s x => (parent_choice ok order r s x).choose
  have spec (s x) := (parent_choice ok order r s x).choose_spec
  have less (s x) (ne : x ≠ s) :
      (δ s (A.End (pick s x))).toNat < (δ s x).toNat := by
    have eq := ((spec s x).2 ne).1.2
    change δ s x = δ s (A.End (pick s x)) + w (pick s x) at eq
    have lo := (r s (A.End (pick s x))).1.nonnegative (by
      rintro _ _ _ ⟨e,_,_,rfl⟩; exact Int.le_of_lt (pos e))
    have := pos (pick s x)
    omega
  let levels := fun s => ranked (fun x => A.End (pick s x)) s
    (fun x => (δ s x).toNat) (less s)
  let tree : V → A.Tree := fun s =>
    ⟨ok.dual,s,pick s,fun x => (spec s x).1,(levels s).choose,
      (levels s).choose_spec.1,(levels s).choose_spec.2⟩
  exact ⟨⟨pos,unique,δ,r,tree,fun _ => rfl,fun s x ne => ((spec s x).2 ne).1.2,
    fun s x e ne => ((spec s x).2 ne).2 e⟩,rfl⟩

end Diameter.Multiple
