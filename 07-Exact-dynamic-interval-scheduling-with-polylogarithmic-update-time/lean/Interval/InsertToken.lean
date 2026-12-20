module

public import Interval.Labels

@[expose] public section

namespace Interval.OrderedKeys.Tree

variable {τ : Domain}

structure Growth (τ : Domain) where
  tree : Tree τ
  moved : List (Token τ)

def rebuild (t : Tree τ) (x : Token τ) : Growth τ :=
  let old := t.elements
  let xs := inject x old
  ⟨median xs.length xs, old⟩

/-- Test size before descending to find the highest violation, so
there is at most one reconstructed region per insertion. -/
def insert (x : Token τ) : (Tree τ) → (Growth τ)
  | .empty => ⟨fork x .empty .empty, []⟩
  | .node n y l r =>
    if x < y then
      if 4*(l.size+1) > 3*(n+1) then rebuild (.node n y l r) x
      else
        let g := insert x l
        ⟨fork y g.tree r, g.moved⟩
    else
      if 4*(r.size+1) > 3*(n+1) then rebuild (.node n y l r) x
      else
        let g := insert x r
        ⟨fork y l g.tree, g.moved⟩

def Stable (t : Tree τ) (g : Growth τ) : Prop :=
  ∀ q ∈ t.elements, q ∉ g.moved → ∀ d a, g.tree.code d a q = t.code d a q

structure Good (t : Tree τ) (x : Token τ) (g : Growth τ) : Prop where
  shape : g.tree.balanced
  ord : g.tree.ordered
  size : g.tree.size = t.size + 1
  has : ∀ q, q ∈ g.tree.elements ↔ q = x ∨ q ∈ t.elements
  stable : Stable t g
  localSize : g.moved.length ≤ t.size
  bill : g.moved.length + g.tree.credit ≤ t.credit + 2*t.height

variable {t l r : Tree τ} {x y : Token τ} {n : Nat}

theorem rebuild_good (b : t.balanced) (o : t.ordered) (paid : t.size ≤ t.credit + 2*t.height) :
    Good t x (t.rebuild x) := by
  let xs := inject x t.elements
  have rebuilt := median_exact (xs := xs) (Nat.le_refl _)
  have shape : (t.rebuild x).tree.balanced := rebuilt.1
  have contents : (t.rebuild x).tree.elements = inject x t.elements := rebuilt.2.1
  have reset : (t.rebuild x).tree.credit = 0 := rebuilt.2.2
  refine ⟨shape, ?_, ?_, ?_, ?_, Nat.le_of_eq b.length, ?_⟩
  · unfold ordered
    rw [contents]
    exact inject_sorted x o
  · rw [← shape.length, contents, (inject_perm x t.elements).length_eq,
      List.length_cons, b.length]
  · intro q
    rw [contents, (inject_perm x t.elements).mem_iff, List.mem_cons]
  · intro q mem nope
    exact False.elim (nope mem)
  · rw [reset]
    change t.elements.length + 0 ≤ _
    rw [b.length]
    omega

theorem stable_left {g : Growth τ} (o : (node n y l r).ordered)
    (stable : Stable l g) :
    Stable (node n y l r) ⟨fork y g.tree r, g.moved⟩ := by
  intro q m no d a
  cases d with
  | zero => rfl
  | succ d =>
    change (fork y g.tree r).code _ _ _ = _
    unfold fork
    rw [code, code]
    split
    next lt => exact stable q (o.lower m lt) no d a
    · rfl

theorem stable_right {g : Growth τ} (o : (node n y l r).ordered)
    (stable : Stable r g) :
    Stable (node n y l r) ⟨fork y l g.tree, g.moved⟩ := by
  intro q m no d a
  cases d with
  | zero => rfl
  | succ d =>
    change (fork y l g.tree).code _ _ _ = _
    unfold fork
    rw [code, code]
    split
    · rfl
    split
    next lt => exact stable q (o.upper m lt) no d (a+2^d)
    · rfl

theorem insert_good (x : Token τ) (b : t.balanced) (o : t.ordered) :
    Good t x (t.insert x) := by
  induction t with
  | empty =>
    refine ⟨⟨rfl, Nat.zero_le _, Nat.zero_le _, True.intro, True.intro⟩,
      ?_, rfl, ?_, ?_, Nat.le_refl _, Nat.le_refl _⟩
    · exact ordered_node.mpr ⟨.nil, .nil, by simp [elements], by simp [elements]⟩
    · intro q; simp [insert, fork, elements]
    · intro q m; contradiction
  | node n y l r il ir =>
    have ⟨num, lb, rb, bl, br⟩ := b
    obtain ⟨ol, or, le, ge⟩ := ordered_node.mp o
    rw [insert]
    split
    next xy =>
      split
      next heavy =>
        apply rebuild_good b o
        rw [size, credit, height, skew]
        omega
      next safe =>
        have left := il bl ol
        have sz := left.size
        have cp := left.localSize
        have bill := left.bill
        refine ⟨⟨rfl, by omega, by omega, left.shape, br⟩, ?_, ?_, ?_,
          stable_left o left.stable, by simp only [size]; omega, ?_⟩
        · refine ordered_node.mpr ⟨left.ord, or, ?_, ge⟩
          intro q m
          rcases (left.has _).mp m with rfl | mem
          · exact Token.weak xy
          · exact le q mem
        · dsimp only [fork]
          rw [size, size]
          omega
        · intro q
          simp only [fork, elements, List.mem_append, List.mem_cons, left.has]
          exact or_assoc
        · simp only [fork, credit, height, skew]
          omega
    next xy =>
      split
      next heavy =>
        apply rebuild_good b o
        rw [size, credit, height, skew]
        omega
      next safe =>
        have right := ir br or
        have sz := right.size
        have cp := right.localSize
        have bill := right.bill
        refine ⟨⟨rfl, by omega, by omega, bl, right.shape⟩, ?_, ?_, ?_,
          stable_right o right.stable, by simp only [size]; omega, ?_⟩
        · refine ordered_node.mpr ⟨ol, right.ord, le, ?_⟩
          intro q m
          rcases (right.has _).mp m with rfl | mem
          · exact xy
          · exact ge q mem
        · dsimp only [fork]
          rw [size, size]
          omega
        · intro q
          simp only [fork, elements, List.mem_append, List.mem_cons, right.has]
          simp only [or_left_comm]
        · simp only [fork, credit, height, skew]
          omega

end Interval.OrderedKeys.Tree
