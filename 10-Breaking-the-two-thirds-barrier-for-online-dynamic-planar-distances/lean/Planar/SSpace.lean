module
public import Planar.SExec
public import Planar.QMerge

@[expose] public section

namespace Planar.SCPU
open Cell Planar.Credit

/-- Allocated objects. The recursive fields represent references.
    An allocation is charged only for the new node. -/
def size : Cell → Nat
  | .nil => 0
  | .atom z => bits z
  | .pair .. => 1

def covers (L : List Cell) : Cell → Prop
  | .nil => True
  | .atom z => .atom z ∈ L
  | .pair a b => .pair a b ∈ L ∧ covers L a ∧ covers L b

variable {L M : List Cell} {x y z : Cell} {p : Cmd} {m n : Nat}

theorem covers.more (h : covers L x) (f : ∀ t ∈ L, t ∈ M) : covers M x := by
  induction x with
  | nil => trivial
  | atom => exact f _ h
  | pair a b l r =>
    simp only [covers] at *
    exact ⟨f _ h.1,l h.2.1,r h.2.2⟩

theorem covers.suffix (h : covers L x) (M : List Cell) : covers (M++L) x :=
  h.more (fun _ z => List.mem_append_right _ z)

theorem covers.hd (h : covers L x) : covers L x.head := by
  cases x with
  | nil | atom => exact True.intro
  | pair => exact h.2.1

theorem covers.tl (h : covers L x) : covers L x.tail := by
  cases x with
  | nil | atom => exact True.intro
  | pair => exact h.2.2

theorem covers.pair (h : covers L x) (e : covers L y) :
    covers (Cell.pair x y::L) (Cell.pair x y) :=
  ⟨List.mem_cons_self,h.more (fun _ z => List.mem_cons_of_mem _ z),
    e.more (fun _ z => List.mem_cons_of_mem _ z)⟩

def arena (L : List Cell) (x : Cell) (n : Nat) :=
  ∃ M : List Cell, total size M ≤ n ∧ covers (M++L) x

theorem keep (t : covers L x) (n) : arena L x n := ⟨[],Nat.zero_le _,t⟩

theorem arena.grow (t : arena L x n) (e : n ≤ m) : arena L x m := by
  obtain ⟨r,a,b⟩ := t
  exact ⟨r,Nat.le_trans a e,b⟩


theorem arena.bind (t : arena L x n) (s : ∀ M, covers M x → arena M y m) :
    arena L y (n+m) := by
  obtain ⟨A,p,q⟩ := t
  obtain ⟨B,r,j⟩ := s _ q
  exact ⟨B++A,by rw [QPiece.total_append]; omega,by rwa [List.append_assoc]⟩

theorem arena.pair (t : arena L x n) (s : arena L y m) : arena L (Cell.pair x y) (n+m+1) := by
  obtain ⟨A,p,q⟩ := t
  obtain ⟨B,r,j⟩ := s
  have u : covers (A++B++L) x := q.more (by
    intro v e; simp only [List.mem_append] at *; grind)
  have v : covers (A++B++L) y := by rw [List.append_assoc]; exact j.suffix _
  exact ⟨Cell.pair x y::(A++B),by rw [total,QPiece.total_append,size];omega,u.pair v⟩

theorem arena.base (x : Cell) (L : List Cell) : arena L x x.weight := by
  induction x with
  | nil => exact keep (x:=nil) (show covers L nil from True.intro) _
  | atom z => exact ⟨[.atom z],by simp [total,size,weight],List.mem_cons_self⟩
  | pair x y i j => exact (i.pair j).grow (by rw [weight];omega)

theorem bit_at (b : Bool) (L : List Cell) : arena L (bit b) 3 := by
  cases b
  · exact keep (x:=nil) (show covers L nil from True.intro) _
  · exact (arena.base (bit true) L).grow (by change Nat.log2 1 + 2 ≤ 3; have : Nat.log2 1 < 2 := (Nat.log2_lt (by decide : (1:Nat) ≠ 0)).mpr (by decide);omega)

theorem allocated (p : Op) (ok : covers L x) : arena L (p.out x) (4*p.price x) := by
  cases p with
  | keep => exact keep ok _
  | left => exact keep ok.hd _
  | right => exact keep ok.tl _
  | null => exact keep (x:=nil) (show covers L nil from True.intro) _
  | empty | record => exact (bit_at _ _).grow (by simp [Op.price])
  | literal z => exact (arena.base _ _).grow (by simp only [Op.out,weight,Op.price];omega)
  | math b =>
    apply (arena.base _ _).grow
    let k := (Op.out x (.math b)).weight
    let t := bits x.head.value + bits x.tail.value + k
    have q : t ≤ t^2 := by rw [Nat.pow_two];exact Nat.le_mul_self _
    change k ≤ 4*(1+t^2)
    unfold t at *;omega


theorem Run.space (a : Run p x y m) (h : covers L x) : arena L y (4*m) := by
  induction a generalizing L with
  | op p _ => exact allocated p h
  | seq _ _ i j => exact ((i h).bind (fun _ q => j q)).grow (by omega)
  | both _ _ i j => exact ((i h).pair (j h)).grow (by omega)
  | yes _ _ _ _ i | no _ _ _ _ i => exact (i h).grow (by omega)
  | leaf _ _ i j => exact ((i h).bind (fun _ q => j q)).grow (by omega)
  | @one _ _ _ _ _ _ _ _ t n _ _ _ i j k =>
    refine ((i h).bind (m:=(0+(4*t+0+1)+1)+4*n) ?_).grow ?_
    · intro M e
      have u := (keep e.2.1 0).pair ((j (L:=M) e.2.2.2.1).pair
        (keep (show covers M nil from True.intro) 0))
      exact u.bind (fun _ r => k r)
    · omega
  | @two _ _ _ _ _ _ _ _ _ _ t o n _ _ _ _ i j k l =>
    refine ((i h).bind (m:=(0+(4*t+(4*o+0+1)+1)+1)+4*n) ?_).grow ?_
    · intro M e
      have u := (keep e.2.1 0).pair ((j (L:=M) e.2.2.2.1).pair
        ((k (L:=M) e.2.2.2.2.2.1).pair (keep (show covers M nil from True.intro) 0)))
      exact u.bind (fun _ r => l r)
    · omega

end Planar.SCPU
