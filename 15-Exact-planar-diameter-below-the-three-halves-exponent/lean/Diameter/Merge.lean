module

public import Diameter.Champions

@[expose] public section

/-!
# One-switch search trees

The rows are stored in a balanced binary tree. An internal node keeps
the cut and a table just for queries straddling that cut. On a whole
interval on one side, the search descends into a single child.
-/

namespace Diameter.Envelope

inductive Tree (X A : Type) where
  | leaf (x : X)
  | node (cut : Nat) (table : A) (l r : Tree X A)
  deriving Repr

/-- All function fields are metered services. The two coordinates of
each query are stored in it. The lower and upper bounds are inclusive. -/
structure Service (X A Q : Type) where
  cmp : X → X → Nat → Meter Bool
  pack : List X → Nat → Meter A
  peek : A → Q → Meter Bool
  single : X → Q → Meter Bool
  lo : Q → Nat
  hi : Q → Nat

variable {X A Q : Type} {f : X → Nat → Int} {n d h : Nat}
  {xs ys : List X} {x : X} {S : Service X A Q}
  {t u : Tree X A}

/-- Finding a row winner uses only stored cut coordinates. -/
def winner (j : Nat) : Tree X A → Meter X
  | .leaf x => ⟨x,1⟩
  | .node m _ l r => if j < m then (winner j l).add 1 else (winner j r).add 1

def test (s : Service X A Q) (q : Q) : Tree X A → Meter Bool
  | .leaf x => (s.single x q).add 1
  | .node m table l r =>
    if s.hi q < m then (test s q l).add 1
    else if m ≤ s.lo q then (test s q r).add 1
    else (s.peek table q).add 1

def probe (s : Service X A Q) (t u : Tree X A) (i : Nat) : Meter Bool :=
  let a := winner i t
  let b := winner i u
  let r := s.cmp a.out b.out i
  ⟨r.out, a.work+b.work+r.work+1⟩

def join (s : Service X A Q) (n : Nat) (rows : List X) (t u : Tree X A) :
    Meter (Tree X A) :=
  let k := bisect (probe s t u) 0 n
  let p := s.pack rows k.out
  ⟨.node k.out p.out t u,k.work+p.work+1⟩

/-- A valid query awards a Boolean pass to each row. A pointwise
improvement throughout its interval carries a pass to the better row. -/
structure Request (X Q : Type) where
  valid : Q → Prop
  pass : Q → X → Prop

/-- Specification of the primitive comparisons and tables.
The instance for fixed-pattern queries is supplied separately. -/
structure Local (s : Service X A Q) (f : X → Nat → Int) (n : Nat)
    (req : Request X Q) (rows : List X) (c d : Nat) : Prop where
  cmp : ∀ x ∈ rows, ∀ y ∈ rows, ∀ i, i < n →
    ((s.cmp x y i).out = true ↔ ¬Lex f n i x y) ∧ (s.cmp x y i).work ≤ d
  pack : ∀ ys, ys.Sublist rows → ys ≠ [] → ∀ i, i ≤ n → (s.pack ys i).work ≤ c*ys.length
  peek : ∀ ys, ys.Sublist rows → ys ≠ [] → ∀ i, i ≤ n → ∀ q, req.valid q →
    s.lo q < i → i ≤ s.hi q →
    ((s.peek (s.pack ys i).out q).out = true ↔ ∃ x ∈ ys, req.pass q x) ∧
      (s.peek (s.pack ys i).out q).work ≤ d
  single : ∀ x ∈ rows, ∀ q, req.valid q →
    ((s.single x q).out = true ↔ req.pass q x) ∧ (s.single x q).work ≤ d
  interval : ∀ q, req.valid q → s.lo q ≤ s.hi q ∧ s.hi q < n
  lift : ∀ q, req.valid q → ∀ x ∈ rows, ∀ y ∈ rows,
    (∀ j, s.lo q ≤ j → j ≤ s.hi q → f x j ≤ f y j) → req.pass q x → req.pass q y

variable {req : Request X Q} {c : Nat}

theorem Local.sub (p : Local S f n req xs c d) (a : ys.Sublist xs) :
    Local S f n req ys c d where
  cmp x hx y hy := p.cmp x (a.subset hx) y (a.subset hy)
  pack zs m := p.pack zs (m.trans a)
  peek zs m := p.peek zs (m.trans a)
  single x hx := p.single x (a.subset hx)
  interval := p.interval
  lift q h x hx y hy := p.lift q h x (a.subset hx) y (a.subset hy)

/-- Simultaneous guarantees for point and whole-block queries. -/
structure Ready (s : Service X A Q) (f : X → Nat → Int) (n : Nat)
    (req : Request X Q) (xs : List X) (t : Tree X A) (h d : Nat) : Prop where
  ne : xs ≠ []
  best : ∀ i, i < n → Best f n i xs (winner i t).out ∧ (winner i t).work ≤ 1+h
  query : ∀ q, req.valid q →
    ((test s q t).out = true ↔ ∃ x ∈ xs, req.pass q x) ∧ (test s q t).work ≤ d+1+h

theorem Ready.leaf (h : Nat) (p : Local S f n req [x] c d) :
    Ready S f n req [x] (.leaf x) h d where
  ne := by simp
  best i _ := ⟨Best.single ..,by simp [winner]⟩
  query q v := by
    obtain ⟨eq,w⟩ := p.single x (by simp) q v
    simp only [test,Meter.add_out,Meter.add_work]
    exact ⟨by simpa using eq,by omega⟩

theorem Ready.split (a : Ready S f n req xs t h d) (b : Ready S f n req ys u h d)
    (s : Separated f n xs ys) (p : Local S f n req (xs++ys) c d) :
    let k := bisect (probe S t u) 0 n
    Cut f n xs ys k.out ∧ k.work ≤ 1 + (2*h+d+4)*depth n := by
  apply cut_search (fee := 2*h+d+3) s
  intro i hi
  obtain ⟨x,cx⟩ := a.best i hi
  obtain ⟨y,cy⟩ := b.best i hi
  obtain ⟨ans,w⟩ := p.cmp _ (List.mem_append_left _ x.1) _ (List.mem_append_right _ y.1) i hi
  exact ⟨ans.trans (leftAt_iff x y).symm, by simp only [probe]; omega⟩

theorem Ready.combine (a : Ready S f n req xs t h d) (b : Ready S f n req ys u h d)
    (s : Separated f n xs ys) (p : Local S f n req (xs++ys) c d) {m : Nat}
    (cut : Cut f n xs ys m) :
    Ready S f n req (xs++ys) (.node m (S.pack (xs++ys) m).out t u) (h+1) d where
  ne := by simp [a.ne]
  best i hi := by
    obtain ⟨x,cx⟩ := a.best i hi
    obtain ⟨y,cy⟩ := b.best i hi
    have key := (cut.2 i hi).trans (leftAt_iff x y)
    rw [winner]
    split
    next lt => exact ⟨x.left y (key.mp lt),by rw [Meter.add_work]; omega⟩
    next ge =>
      have hxy := Classical.byContradiction (fun k => ge (key.mpr k))
      exact ⟨x.right y hxy,by rw [Meter.add_work]; omega⟩
  query q v := by
    obtain ⟨lo,hi⟩ := p.interval q v
    rw [test]
    split
    next early =>
      obtain ⟨e,w⟩ := a.query q v
      obtain ⟨x0,m0,dom⟩ := ((cut.2 _ hi).mp early).dominates s
      refine ⟨?_,by rw [Meter.add_work]; omega⟩
      rw [Meter.add_out,e]
      constructor
      · rintro ⟨x,mx,px⟩
        exact ⟨x,List.mem_append_left _ mx,px⟩
      · rintro ⟨y,my,py⟩
        rcases List.mem_append.mp my with mem|mem
        · exact ⟨y,mem,py⟩
        exact ⟨x0,m0,p.lift q v y my x0 (List.mem_append_left _ m0)
          (fun j _ jh => dom y mem j jh (by omega)) py⟩
    split
    next late =>
      obtain ⟨e,w⟩ := b.query q v
      obtain ⟨best,_⟩ := b.best (S.lo q) (by omega)
      have neg : ¬LeftAt f n xs ys (S.lo q) :=
        fun h => (Nat.not_lt.mpr late) ((cut.2 _ (by omega)).mpr h)
      have dom := right_dominates neg s best
      refine ⟨?_,by rw [Meter.add_work]; omega⟩
      rw [Meter.add_out,e]
      constructor
      · rintro ⟨y,my,py⟩
        exact ⟨y,List.mem_append_right _ my,py⟩
      · rintro ⟨x,mx,px⟩
        rcases List.mem_append.mp mx with mem|mem
        · exact ⟨_,best.1,p.lift q v x mx _ (List.mem_append_right _ best.1)
            (fun j lj jh => dom x mem j lj (by omega)) px⟩
        exact ⟨x,mem,px⟩
    next neither =>
      obtain ⟨e,w⟩ := p.peek (xs++ys) (.refl _) (by simp [a.ne]) m cut.1 q v
        (by omega) (by omega)
      exact ⟨e,by rw [Meter.add_work]; omega⟩

/-- A conservative per-row charge for one merge. -/
def extra (n h c d : Nat) := c+2+(2*h+d+4)*depth n

theorem Ready.join_ok (a : Ready S f n req xs t h d) (b : Ready S f n req ys u h d)
    (s : Separated f n xs ys) (p : Local S f n req (xs++ys) c d) :
    let r := join S n (xs++ys) t u
    Ready S f n req (xs++ys) r.out (h+1) d ∧ r.work ≤ extra n h c d * (xs++ys).length := by
  obtain ⟨cut,w⟩ := a.split b s p
  have ne : xs++ys ≠ [] := by simp [a.ne]
  have fee := p.pack (xs++ys) (.refl _) ne _ cut.1
  have block := Nat.mul_le_mul_left (2+(2*h+d+4)*depth n) (List.length_pos_iff.mpr ne)
  rw [Nat.mul_one] at block
  refine ⟨a.combine b s p cut,?_⟩
  dsimp only [join,extra]
  rw [Nat.add_assoc c,Nat.add_mul]
  omega

end Diameter.Envelope
