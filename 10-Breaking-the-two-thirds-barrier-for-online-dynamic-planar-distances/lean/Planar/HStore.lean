module
public import Planar.HReach

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit QCircuit
variable {K : Nat}

namespace Store
variable (s : Store)

end Store

/-- Logical witnesses. Neither field is a machine instruction. -/
structure Names where
  L : List Cell
  id : Cell → Nat

namespace Names
variable (p : Names)
abbrev knows := Known p.L
abbrev node := material p.id
abbrev edge := edges p.L
def refs (i : Nat) := total (fun x => (p.node x).out i) p.L
def active (i : Nat) := ∃ x ∈ p.L, p.id x = i
def Holds (i : Nat) := ∃ x, p.knows x ∧ p.id x = i
def extendsTo (q : Names) := ∀ x, p.knows x → q.knows x ∧ q.id x = p.id x

theorem refl : p.extendsTo p := fun _ v => ⟨v,rfl⟩
end Names

variable {s : Store} {p q r : Names} {x y : Cell} {d : Nat}

theorem Names.extendsTo.trans (a : p.extendsTo q) (b : q.extendsTo r) : p.extendsTo r :=
  fun x u => ⟨(b _ (a x u).1).1,((b _ (a x u).1).2.trans (a x u).2)⟩

theorem Names.extendsTo.node (a : p.extendsTo q) (h : p.edge x) : q.node x = p.node x := by
  unfold Names.node material;rw [(a _ h.1).2,(a _ h.2).2]

theorem Names.extendsTo.edge (a : p.extendsTo q) (h : p.edge x) : q.edge x :=
  ⟨(a _ h.1).1,(a _ h.2).1⟩

structure Shape (K : Nat) (p : Names) : Prop where
  unique : p.L.Nodup
  real : nil ∉ p.L
  closed : Closed p.L
  null : p.id nil = 0
  one : Separates p.L p.id
  bound : ∀ x ∈ p.L, p.id x ≤ K

structure Valid (K : Nat) (s : Store) (p : Names)  : Prop extends Shape K p where
  main : p.Holds s.root
  free : s.unused.Nodup
  available : ∀ i ∈ s.unused, 0 < i ∧ i ≤ K ∧ ¬p.active i
  capacity : p.L.length+s.unused.length = K
  slot : ∀ x ∈ p.L, s.slot (p.id x) = p.node x
  alive : ∀ i, s.slot i ≠ blank → p.active i
  table : ∀ x ∈ p.L, s.table (p.node x) = p.id x
  found : ∀ a, s.table a ≠ 0 → ∃ x ∈ p.L, p.node x = a
  counted : ∀ i, s.refs i = p.refs i + hit s.root i
  queued : ∀ i, s.slot i ≠ blank → s.refs i = 0 → i ∈ s.todo
  tasks : ∀ i ∈ s.todo, i ≤ K

theorem Shape.positive (b : Shape K p) (m : x ∈ p.L) : p.id x ≠ 0 :=
  fun h => b.real ((b.one x nil (.inr m) (.inl rfl) (h.trans b.null.symm)) ▸ m)

theorem Shape.name (b : Shape K p) (m : x ∈ p.L) : p.node x ≠ blank := by
  intro q
  exact occupied (fun h => b.real (h ▸ m)) (congrArg Frame.tag q)

theorem Shape.ident (b : Shape K p) (m : x ∈ p.L) (n : y ∈ p.L) (h : p.id x = p.id y) :
    x = y := b.one _ _ (.inr m) (.inr n) h

theorem Shape.range (b : Shape K p) (m : p.knows x) : p.id x ≤ K := by
  rcases m with rfl|m
  · rw [b.null];exact Nat.zero_le _
  exact b.bound _ m

theorem Valid.nil (b : Valid K s p) : s.slot 0 = blank := by
  apply Classical.byContradiction
  intro h;obtain ⟨_,m,q⟩ := b.alive _ h;exact b.positive m q

theorem Valid.busy (b : Valid K s p) (m : x ∈ p.L) : s.slot (p.id x) ≠ blank := by
  rw [b.slot _ m];exact b.name m

theorem Valid.get (b : Valid K s p) (m : p.knows x) : s.slot (p.id x) = p.node x := by
  rcases m with rfl|m
  · rw [b.null,b.nil];simp [Names.node,material,lhs,rhs,tag,b.null,blank]
  exact b.slot _ m

theorem Valid.root_bound (b : Valid K s p) : s.root ≤ K := by
  obtain ⟨x,m,e⟩ := b.main;rw [←e];exact b.range m

theorem Valid.cold (b : Valid K s p) (h : p.edge x) (q : x ∉ p.L) :
    s.table (p.node x) = 0 := by
  apply Classical.byContradiction;intro g
  obtain ⟨y,v,z⟩ := b.found _ g
  exact q (b.one.node (b.closed _ v) h z ▸ v)

def load (s : Store) (p : Names) := 2*p.L.length+s.todo.length

end Planar.SCPU.Heap
