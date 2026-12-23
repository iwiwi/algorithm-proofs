module

public import Diameter.Envelope
public import Diameter.Tables

@[expose] public section

/-!
# A table at a cut

The entry for a name is the maximum, over the rows at the node, of the
minimum against that name. The absolute scalar offset is not tabulated.
A cut not straddled by a block uses a menu of size zero.
-/

namespace Diameter.Envelope

open Meter

structure Block where
  lo : Nat
  hi : Nat
  id : Nat
  deriving Repr, DecidableEq, Inhabited

structure Question where
  block : Block
  name : Nat
  bound : Int
  deriving Repr, Inhabited

/-- Shared list of admissible blocks and their normalized weight vectors. -/
structure Patterns where
  allowed : Block → Prop
  count : Block → Nat
  value : Block → Nat → Nat → Int

variable {X : Type}

def Patterns.valid (p : Patterns) (q : Question) :=
  p.allowed q.block ∧ q.name < p.count q.block

def Patterns.pass (p : Patterns) (f : X → Nat → Int) (q : Question) (x : X) :=
  ∀ j, q.block.lo ≤ j → j ≤ q.block.hi → q.bound ≤ f x j + p.value q.block q.name j

def Patterns.req (p : Patterns) (f : X → Nat → Int) : Request X Question :=
  ⟨p.valid,p.pass f⟩

/-- The shared catalogue gives one block and its number of names per cut.
The two services charged here are a suffix comparison and a single-row
minimum, with the query shift omitted. -/
structure Menu (X : Type) where
  catalogue : Array (Block × Nat)
  compare : X → X → Nat → Meter Bool
  score : X → Block → Nat → Meter Int

namespace Menu

def fill (m : Menu X) (xs : List X) (k : Nat) : Meter (Array Int) :=
  let b := read m.catalogue k
  (tabulate b.out.2 (fun j => highest (fun x => m.score x b.out.1 j) xs)).add (b.work+1)

def use (data : Array Int) (q : Question) : Meter Bool :=
  let r := read data q.name
  ⟨decide (q.bound ≤ r.out),r.work+1⟩

def atRow (m : Menu X) (x : X) (q : Question) : Meter Bool :=
  let r := m.score x q.block q.name
  ⟨decide (q.bound ≤ r.out),r.work+1⟩

def service (m : Menu X) : Service X (Array Int) Question :=
  ⟨m.compare,m.fill,use,m.atRow,(·.block.lo),(·.block.hi)⟩

/-- Data requirements independent of the rows at any particular cut. -/
structure Indexed (m : Menu X) (p : Patterns) (f : X → Nat → Int)
    (n : Nat) (rows : List X) (names fee : Nat) : Prop where
  compare : ∀ x ∈ rows, ∀ y ∈ rows, ∀ i, i < n →
    ((m.compare x y i).out = true ↔ ¬Lex f n i x y) ∧ (m.compare x y i).work ≤ fee
  width : ∀ b, p.allowed b → b.lo ≤ b.hi ∧ b.hi < n
  cut : ∀ b, p.allowed b → ∀ k, b.lo < k → k ≤ b.hi →
    (read m.catalogue k).out = (b,p.count b)
  bound : ∀ k, k ≤ n → (read m.catalogue k).out.2 ≤ names
  listed : ∀ k, k ≤ n → ∀ j, j < (read m.catalogue k).out.2 →
    p.allowed (read m.catalogue k).out.1 ∧ j < p.count (read m.catalogue k).out.1
  score : ∀ x ∈ rows, ∀ q, p.valid q →
    (q.bound ≤ (m.score x q.block q.name).out ↔ p.pass f q x) ∧
      (m.score x q.block q.name).work ≤ fee

variable {m : Menu X} {p : Patterns} {f : X → Nat → Int} {n names fee k : Nat}
  {rows ys : List X}

def rowRate (names fee : Nat) := 3 + (fee+4)*names

theorem fill_work (t : Indexed m p f n rows names fee)
    (sub : ys.Sublist rows) (ne : ys ≠ []) (kn : k ≤ n) :
    (m.fill ys k).work ≤ rowRate names fee*ys.length := by
  let b := (read m.catalogue k).out
  have w (j : Nat) (hj : j < b.2) :
      (highest (fun x => m.score x b.1 j) ys).work ≤ (fee+1)*ys.length :=
    highest_work ne (fun x h => (t.score x (sub.subset h) ⟨b.1,j,0⟩
      (t.listed k kn j hj)).2)
  have tab := tabulate_work (g:=fun j => highest (fun x => m.score x b.1 j) ys) w
  have count := Nat.mul_le_mul_left ((fee+1)*ys.length+3) (t.bound k kn)
  have pos := List.length_pos_iff.mpr ne
  have coeff : (fee+1)*ys.length+3 ≤ (fee+4)*ys.length := by
    rw [Nat.add_mul fee 1, Nat.add_mul fee 4, Nat.one_mul]
    omega
  have sum := Nat.le_trans count (Nat.mul_le_mul_right names coeff)
  rw [Nat.mul_right_comm _ ys.length names] at sum
  unfold rowRate
  rw [Nat.add_mul]
  change 1+1 + (tabulate b.2 (fun j => highest (fun x => m.score x b.1 j) ys)).work ≤ _
  change ((fee+1)*ys.length+3)*b.2 ≤ _ at sum
  omega

theorem fill_hit (t : Indexed m p f n rows names fee)
    (sub : ys.Sublist rows) (ne : ys ≠ []) {q : Question} (v : p.valid q)
    (l : q.block.lo < k) (r : k ≤ q.block.hi) :
    (use (m.fill ys k).out q).out = true ↔ ∃ x ∈ ys, p.pass f q x := by
  have cat := t.cut q.block v.1 k l r
  simp only [use,fill,Meter.add_out,cat,decide_eq_true_eq]
  rw [tabulate_read v.2,highest_spec _ _ ne]
  constructor
  · rintro ⟨x,h,mn⟩
    exact ⟨x,h,(t.score x (sub.subset h) q v).1.mp mn⟩
  · rintro ⟨x,h,good⟩
    exact ⟨x,h,(t.score x (sub.subset h) q v).1.mpr good⟩

theorem local_spec (t : Indexed m p f n rows names fee) :
    Local m.service f n (p.req f) rows (rowRate names fee) (fee+2) where
  cmp x mx y my i hi := by
    obtain ⟨eq,w⟩ := t.compare x mx y my i hi
    exact ⟨eq,Nat.le_trans w (Nat.le_add_right _ _)⟩
  pack _ sub ne _ kn := fill_work t sub ne kn
  peek _ sub ne _ _ _ v l r :=
    ⟨fill_hit t sub ne v l r, show 1+1 ≤ fee+2 by omega⟩
  single x hx q v := by
    obtain ⟨eq,w⟩ := t.score x hx q v
    exact ⟨(decide_eq_true_iff ..).trans eq,show (m.score x q.block q.name).work+1 ≤ _ by omega⟩
  interval q v := t.width q.block v.1
  lift q _ x _ y _ dom win j lo hi :=
    Int.le_trans (win j lo hi) (Int.add_le_add_right (dom j lo hi) _)

end Menu
end Diameter.Envelope
