module

public import Two.Access

@[expose] public section

namespace Two.Machine

open Cell

def height (a b : Int) : Nat :=
  if a = b then 1 else 2 + (b-a).natAbs.log2

theorem height_drop {a b c d : Int} (ab : a < b) (cd : c ≤ d)
    (le : 2*(d-c) ≤ b-a) : 1+height c d ≤ height a b := by
  unfold height
  rw [ite_eq_right (by omega : ¬a=b)]
  split
  · omega
  next e =>
    have s : 2*(d-c).natAbs ≤ (b-a).natAbs := by omega
    have t := Nat.log2_two_mul (n:=(d-c).natAbs) (by omega)
    have q := logUpper (k:=(b-a).natAbs.log2 + 1)
      (Nat.le_trans (Nat.succ_le_succ s) (twoBound _)) (by omega)
    omega

variable {δ : Nat} {I : Type} {D : Context I} {l r z : I → Int}

theorem Short.inside (a : Short D l) (b : Short D r)
    (lo : ∀ i, l i ≤ z i) (hi : ∀ i, z i ≤ r i) : Short D z := by
  refine Poly.mono (Poly.add a b) fun i => ?_
  have := lo i
  have := hi i
  by_cases e : (z i).natAbs ≤ (l i).natAbs
  · have := bits_mono e
    omega
  · have := bits_mono (show (z i).natAbs ≤ (r i).natAbs by omega)
    omega

structure Window (l r z : I → Int) where
  i : I
  a : Int
  b : Int
  la : l i ≤ a
  az : a ≤ z i
  zb : z i ≤ b
  br : b ≤ r i

def searchLoop (D : Context I) (h : ∀ i, l i ≤ z i ∧ z i ≤ r i) :
    Loop D (Window l r z) where
  root w := w.i
  initial i := ⟨i,l i,r i,Int.le_refl _,(h i).1,(h i).2,Int.le_refl _⟩
  same _ := rfl
  state w := pair (num w.a) (num w.b)
  potential w := height w.a w.b
  bill _ := 1

def searchOut (D : Context I) (w : Window l r z) : Cell :=
  if w.a = w.b then stop (num w.a) else
  let mid := (w.a+w.b)/2
  if z w.i ≤ mid then more (D.input w.i) (pair (num w.a) (num mid))
  else more (D.input w.i) (pair (num (mid+1)) (num w.b))

/-- Locate a hidden integer by threshold tests in a known closed bracket. -/
def bisect (hl : Word δ D l) (hr : Word δ D r) (h : ∀ i, l i ≤ z i ∧ z i ≤ r i)
    (oracle : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      ∀ {x : J → Int}, Word δ E x → (∀ j, l (f j) ≤ x j ∧ x j ≤ r (f j)) →
      Test δ E (fun j => z (f j) ≤ x j)) : Word (δ+1) D z := by
  have m := Poly.add (Poly.const D 1) (hl.small.sub hr.small)
  let L := searchLoop D h
  refine ⟨Work.fast (m:=fun i => 1 + bits (l i - r i)) ?_ m,
    hl.small.inside hr.small (fun i => (h i).1) (fun i => (h i).2)⟩
  apply L.run (out:=searchOut D)
  · exact (hl.read.both hr.read).weaken (by intro; omega)
  · intro i
    change height (l i) (r i) ≤ _
    unfold height bits
    rw [show (r i - l i).natAbs = (l i - r i).natAbs by omega]
    split <;> omega
  · have base := Access.loop L
    have lo := hl.small.atCtx base
    have hi := hr.small.atCtx base
    have pairRead : Fast δ L.ctx (fun w => pair (num w.a) (num w.b)) := L.stateFast
    have a : Word δ L.ctx (fun w => w.a) :=
      ⟨pairRead.left,lo.inside hi (fun w => w.la)
        (fun w => Int.le_trans w.az (Int.le_trans w.zb w.br))⟩
    have b : Word δ L.ctx (fun w => w.b) :=
      ⟨pairRead.right,lo.inside hi
        (fun w => Int.le_trans w.la (Int.le_trans w.az w.zb)) (fun w => w.br)⟩
    have mid := (a.add b).div (Word.int _ 2)
    have q := oracle base mid (fun w => by
      change l w.i ≤ (w.a+w.b)/2 ∧ (w.a+w.b)/2 ≤ r w.i
      have := w.la
      have := w.az
      have := w.zb
      have := w.br
      omega)
    have yes := L.more id (a.read.both mid.read)
    have no := L.more id ((mid.add (Word.int _ 1)).read.both b.read)
    exact (a.test b).ite a.read.stop (q.ite yes no)
  · intro w
    have la := w.la
    have az := w.az
    have zb := w.zb
    have br := w.br
    unfold searchOut
    split
    · left
      exact ⟨by change stop (num w.a) = stop (num (z w.i)); rw [show w.a = z w.i by omega],
        by simp [L,searchLoop,height]; split <;> omega⟩
    · right
      dsimp only
      split
      · refine ⟨⟨w.i,w.a,(w.a+w.b)/2,la,az,by omega,by omega⟩,rfl,rfl,?_⟩
        exact height_drop (by omega : w.a < w.b)
          (by omega : w.a ≤ (w.a+w.b)/2) (by dsimp only; omega)
      · refine ⟨⟨w.i,(w.a+w.b)/2+1,w.b,by omega,by omega,zb,br⟩,rfl,rfl,?_⟩
        exact height_drop (by omega : w.a < w.b)
          (by omega : (w.a+w.b)/2+1 ≤ w.b) (by dsimp only; omega)

end Two.Machine
