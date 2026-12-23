module

public import Diameter.Bisection

@[expose] public section

/-!
# Triangulations of intervals

A tree describes triangles by the third vertex opposite the current
interval. An edge is implicit at every node, including a leaf.
-/

namespace Diameter.Polygon

abbrev Edges := Nat → Nat → Prop

structure Filled (p : Edges) : Prop where
  separate : ∀ {a b c d : Nat}, a < b → b < c → c < d → p a c → p b d → False
  split : ∀ {a b : Nat}, p a b → a+1 < b →
    ∃ c, a < c ∧ c < b ∧ p a c ∧ p c b

inductive Tree where
  | leaf
  | fork (pivot : Nat) (left right : Tree)
  deriving Inhabited, Repr

inductive Fits (p : Edges) : Nat → Nat → Tree → Prop where
  | leaf {a b} : p a b → a+1 = b → Fits p a b .leaf
  | fork {a i b s t} : p a b → Fits p a i s → Fits p i b t →
    Fits p a b (.fork i s t)

def Tree.nodes : Tree → Nat
  | .leaf => 1
  | .fork _ s t => 1 + s.nodes + t.nodes

def Tree.dump (a b : Nat) (t : Tree) (tail : List (Nat × Nat)) :
    Meter (List (Nat × Nat)) :=
  match t with
  | .leaf => ⟨(a,b)::tail,1⟩
  | .fork i s u =>
    let right := u.dump i b tail
    let left := s.dump a i right.out
    ⟨(a,b)::left.out,left.work + right.work + 1⟩

variable {p g : Edges} {a i j b : Nat} {t : Tree}

namespace Fits

theorem lt (h : Fits p a b t) : a < b := by
  induction h with
  | leaf _ adj => omega
  | fork _ _ _ ih jh => omega

theorem edge (h : Fits p a b t) : p a b := by cases h <;> assumption

theorem size (h : Fits p a b t) : t.nodes + 1 = 2 * (b-a) := by
  induction h with
  | leaf _ adj => simp only [Tree.nodes]; omega
  | fork _ l r ih jh =>
    have := l.lt
    have := r.lt
    simp only [Tree.nodes]
    omega

/-- The triangulation within a retained edge is inherited exactly. -/
theorem inheritTree (h : Fits g a b t) (G : Filled g) (P : Filled p)
    (sub : ∀ {i j}, a ≤ i → j ≤ b → p i j → g i j) (keep : p a b) :
    Fits p a b t := by
  induction h with
  | leaf _ adj => exact .leaf keep adj
  | @fork a i b s t _ l r ih jh =>
    have ai := l.lt
    have ib := r.lt
    obtain ⟨j,aj,jb,x,y⟩ := P.split keep (by omega)
    have eq : j = i := by
      rcases Nat.lt_trichotomy j i with lo | eq | hi
      · exact (G.separate aj lo ib l.edge (sub (by omega) (by omega) y)).elim
      · exact eq
      exact (G.separate ai hi jb (sub (by omega) (by omega) x) r.edge).elim
    subst j
    exact .fork keep (ih (fun u v z => sub u (by omega) z) x)
      (jh (fun u v z => sub (by omega) v z) y)

/-- The array output omits no neighbor, even if the tree was skew. -/
theorem dump_spec (h : Fits p a b t) (P : Filled p) (tail : List (Nat × Nat)) :
    (t.dump a b tail).work = t.nodes ∧
    (t.dump a b tail).out.length = t.nodes + tail.length ∧
    ∀ i j, (i,j) ∈ (t.dump a b tail).out ↔
      (a ≤ i ∧ i < j ∧ j ≤ b ∧ p i j) ∨ (i,j) ∈ tail := by
  induction h generalizing tail with
  | @leaf a b edge adj =>
    simp only [Tree.dump,Tree.nodes,List.length_cons,List.mem_cons,Prod.mk.injEq]
    refine ⟨trivial,by omega,fun i j => ?_⟩
    constructor
    · rintro (⟨rfl,rfl⟩|hit)
      · exact .inl ⟨by omega,by omega,by omega,edge⟩
      exact .inr hit
    rintro (⟨_,_,_,_⟩|hit)
    · left; omega
    exact .inr hit
  | @fork a k b s t edge l r ih jh =>
    obtain ⟨w₁,n₁,f₁⟩ := jh tail
    obtain ⟨w₂,n₂,f₂⟩ := ih (t.dump k b tail).out
    have ak := l.lt
    have kb := r.lt
    simp only [Tree.dump,Tree.nodes,List.length_cons,List.mem_cons,Prod.mk.injEq]
    refine ⟨by omega,by omega,fun i j => ?_⟩
    rw [f₂,f₁]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨_,_,_,e⟩|⟨_,_,_,e⟩|hit)
      · exact .inl ⟨by omega,by omega,by omega,edge⟩
      · exact .inl ⟨by omega,by omega,by omega,e⟩
      · exact .inl ⟨by omega,by omega,by omega,e⟩
      exact .inr hit
    rintro (⟨ai,ij,jb,e⟩|hit)
    · by_cases lo : j ≤ k
      · exact .inr (.inl ⟨ai,ij,lo,e⟩)
      by_cases hi : k ≤ i
      · exact .inr (.inr (.inl ⟨hi,ij,jb,e⟩))
      have ni : ¬a < i := fun u => P.separate u (by omega) (by omega) l.edge e
      have nj : ¬j < b := fun v => P.separate (by omega) (by omega) v e r.edge
      left; omega
    exact .inr (.inr (.inr hit))

end Fits

end Diameter.Polygon
