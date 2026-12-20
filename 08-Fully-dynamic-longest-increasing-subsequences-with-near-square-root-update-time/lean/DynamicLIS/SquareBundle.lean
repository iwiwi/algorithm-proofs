module

public import DynamicLIS.SquareBump

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square
open Machine Measured

variable {K : Type} {x y z v p q e u l r a b : Value K}
  {i j k m n W t d h H : Nat} {self f g c cmp : Code}
  {xs ys zs ws vs : List K} {A B C : K}

variable [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [DecidableLT K] [DecidableLE K]

open Jumps

variable {s s' l' r' : STree K} {a₁ a₂ a₃ a₄ o : Counts} {u' v' w' : Bundle K}
  {F G B' C' L R U V Y Z : K} {q' p' : Value K}

def boxRow (lo : Option K) (c : Counts) (body : Value K) :=
  Value.pair (.pair (opt lo) (chart c)) body

def rows : Bundle K → Value K
  | .nil c => boxRow none c (.nat 0)
  | .tip A c => boxRow (some A) c (.key A)
  | .fork A l r c => boxRow ((l.low).or r.low) c (forked A (rows l) (rows r))

def header (f : Code) := f.getL.getL
def root (f : Code) := f.getL.getR
def lower (f : Code) := f.getR.getR.getL
def upper (f : Code) := f.getR.getR.getR

theorem atHeader (hv : Runs W self f x (rows v') t) :
    Runs W self (header f) x (opt v'.low) (t+6) := by
  cases v' <;> exact hv.getL.getL

theorem atRoot (hv : Runs W self f x (rows v') t) :
    Runs W self (root f) x (chart v'.root) (t+6) := by
  cases v' <;> exact hv.getL.getR

def rowArg (A : K) (l r : Bundle K) (c : Counts) :=
  Value.pair (forked A (rows l) (rows r)) (chart c)

def node :=
  let x := header lo.getR.getL
  let y := header lo.getR.getR
  Code.pair (.pair (.branch (isKey x) x y) hi) lo

theorem node_ok (hw : 0<W) (A : K) (u v : Bundle K) (c : Counts) :
    Runs W self node (rowArg A u v c) (rows (.fork A u v c)) 45 := by
  have l' : Runs W self lo (rowArg A u v c) _ 1 := .left
  have r' : Runs W self hi (rowArg A u v c) _ 1 := .right
  have hx := atHeader l'.getR.getL
  have hy := atHeader l'.getR.getR
  rw [rows]
  cases he : u.low <;> rw [he] at hx
  · exact ((((noKey (i:=0) hx).miss hy).pair r').pair l').weaken (by omega)
  · exact ((((someKey hx hw).hit hx).pair r').pair l').weaken (by omega)

def single := Code.pair .copy lo

theorem single_ok (A : K) (c : Counts) :
    Runs W self single (.pair (.key A) (chart c)) (rows (.tip A c)) 5 :=
  Runs.copy.pair Runs.left

def buildBody :=
  let make := fun a => Code.thenDo (.pair a hi) .again
  let children := Code.pair (make lo.getR.getL) (make lo.getR.getR)
  let tree := Code.thenDo (.pair (.pair lo.getL children) hi) node
  Code.branch lo.test tree (.pair .copy lo)

theorem build_body (hw : 0<W) (s : STree K) (o : Counts) :
    Runs W buildBody buildBody (.pair (axis s) (chart o))
      (rows (blankBundle o s)) (100*s.nodes) := by
  induction s with
  | nil =>
    have l' : Runs W buildBody lo (.pair (axis .nil) (chart o) : Value K) _ 1 := .left
    exact (l'.test_num.miss (Runs.copy.pair l')).weaken (by rw [Tree.nodes];omega)
  | tip A v =>
    have h : Runs W buildBody lo.test (.pair (.key A) (chart o)) (.ofBool false) 4 :=
      Runs.left.seq (.atom .isPair (Nat.zero_le _))
    exact (h.miss (single_ok _ _)).weaken (by rw [Tree.nodes];omega)
  | fork A l r v il ir =>
    have l' : Runs W buildBody lo (.pair (forked A (axis l) (axis r)) (chart o)) _ 1 := .left
    have a' := (l'.getR.getL.pair Runs.right).call il
    have b' := (l'.getR.getR.pair Runs.right).call ir
    have j := ((l'.getL.pair (a'.pair b')).pair Runs.right).seq (node_ok hw _ _ _ _)
    exact ((l'.test_pair hw).hit j).weaken (by rw [Tree.nodes];omega)

theorem encoded_mass (h : Encodes s a₁ xs) : mass a₁≤xs.length := by
  by_cases hp : 0<mass a₁
  · obtain ⟨A,_,he⟩ := h.align.last hp
    rw [←h.align.full he,h.eq]
    exact rank_le_length _ _
  omega

theorem brief_mass (h : Brief s ws xs a₁) : Aligned s a₁ ∧ mass a₁≤ws.length := by
  obtain ⟨_,hg,he⟩ := h
  exact ⟨he.align,Nat.le_trans (encoded_mass he) hg.length⟩

theorem normal_bound (h : Normal s ws xs ys a₁) (hs : Sorted xs) (A : K) :
    offset xs A ys.head? + atKey s a₁ A ≤ xs.length+ws.length := by
  rcases (h.atMax A).2 with he|⟨B,_,he⟩
  · omega
  · rw [←he]
    exact Nat.le_trans (score_le hs ws A B)
      (Nat.le_trans (rank_le_length _ _) (run_bound hs ws))

theorem normal_mass (h : Normal s ws xs ys a₁) (hs : Sorted xs) :
    mass a₁≤xs.length+ws.length := by
  by_cases hp : 0<mass a₁
  · obtain ⟨A,_,he⟩ := h.align.last hp
    rw [←h.align.full he]
    have := normal_bound h hs A
    omega
  omega

end DynamicLIS.Square
