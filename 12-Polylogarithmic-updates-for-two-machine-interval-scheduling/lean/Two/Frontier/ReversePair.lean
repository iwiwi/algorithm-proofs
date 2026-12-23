module
public import Two.Frontier.Switched
public import Two.Frontier.MirrorRead
public import Two.Frontier.TriQuery

@[expose] public section
namespace Two.Machine
open Keys Cell Duo

/-- A scan for the second adjoint carries both ordinary adjoints and
the first output at its rightmost feasible input. -/
def reversePair (P : Int) (a : Triple) (y : Int) :=
  pair (num (adj P a.duo.f y)) (pair (num (adj P a.duo.d y)) (num (floorOut P a.duo.f y)))

structure InverseAnswer (δ : Nat) (D : Context I) (P : I → Int) (a : I → Triple) (y : I → Int) where
  first : Word δ D (fun i => adj (P i) (a i).duo.f (y i))
  last : Word δ D (fun i => adj (P i) (a i).duo.d (y i))
  level : Word δ D (fun i => floorOut (P i) (a i).duo.f (y i))

variable {δ : Nat} {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P y : I → Int} {a b : I → Triple} {d : I → Two.Window}

theorem shortAdj {f : I → Int → Int} (p : Period δ D P) (x : Word δ D y)
    (c : ∀ i, Circle (P i) (f i)) (down : ∀ i z, f i z ≤ z)
    (r : ∃ B : I → Int, Short D B ∧ ∀ i z, z-B i ≤ f i z) :
    Short D (fun i => adj (P i) (f i) (y i)) := by
  obtain ⟨B,s,h⟩ := r
  refine x.small.inside (x.small.add s)
    (fun i => (adj_le (p.pos _) (c i) ..).mpr (down _ _)) ?_
  intro i
  have := h i (adj (P i) (f i) (y i))
  have := adj_at (p.pos i) (c i) (y i)
  omega

def Limited.decodeBack (p : Period δ D P) (v : Limited D P a) (x : Word δ D y)
    (u : Fast δ D (fun i => reversePair (P i) (a i) (y i))) :
    InverseAnswer δ D P a y := by
  obtain ⟨B,s,b⟩ := v.bounded
  have h := shortAdj (f:=fun i => (a i).duo.f) p x (fun i => (v.ok i).core.base)
    (fun i => (v.ok i).low) ⟨B,s,b⟩
  refine ⟨⟨u.left,h⟩,⟨u.right.left,?_⟩,⟨u.right.right,?_⟩⟩
  · exact shortAdj p x (fun i => (v.ok i).core.high)
      (fun i => (v.ok i).front) ⟨B,s,fun i z => Int.le_trans (b i z) ((v.ok i).core.le _)⟩
  exact (h.sub s).inside x.small (fun i => b i _) (fun i => adj_at (p.pos _) (v.ok i).core.base _)

theorem Limited.firstSize (p : Period δ D P) (v : Limited D P a) :
    Short D (fun i => adj (P i) (a i).duo.f 0) := by
  obtain ⟨B,s,b⟩ := v.bounded
  exact smallInverse p (fun i => (v.ok i).core.base) (fun i => (v.ok i).low) ⟨B,s,b⟩

theorem Limited.lastSize (p : Period δ D P) (v : Limited D P a) :
    Short D (fun i => adj (P i) (a i).duo.d 0) := by
  obtain ⟨B,s,b⟩ := v.bounded
  exact smallInverse p (fun i => (v.ok i).core.high) (fun i => (v.ok i).front)
    ⟨B,s,fun i z => Int.le_trans (b i z) ((v.ok i).core.le _)⟩

theorem Limited.markSize (p : Period δ D P) (v : Limited D P a) :
    Short D (fun i => adj (P i) (a i).mark 0) := by
  obtain ⟨B,s,b⟩ := v.bounded
  exact smallInverse p (fun i => (v.ok i).residual) (fun i => (v.ok i).marked)
    ⟨B,s,fun i z => Int.le_trans (b i z) ((v.ok i).above _)⟩

def Limited.turn (p : Period δ D P) (u : Limited D P a) (v : Limited D P b)
    (l : ∀ i, Window.Links (P i) (a i) (b i) (d i))
    (mid : SetRead δ D (fun i => (d i).data.mid))
    (m : Fast δ D (fun i => (d i).moves (P i) (a i))) (x : Word δ D y)
    (r : InverseAnswer δ D P b y) :
    Fast δ D (fun i => reversePair (P i) (a i) (y i)) := by
  have c (i : I) := (u.ok i).core
  have h (i : I) := (v.ok i).core
  have k := u.firstSize p
  unfold Window.moves sheet at m
  have first := (readFloor p (fun i => (c i).base.adjoint (p.pos i)) k
    m.left.right x r.first).eq fun i => (l i).ordinary.fast.reverse (p.pos _) (c i).base
      (h i).base (l i).valid.1.1 (y i)
  have a₀ := readFloor p (fun i => (c i).base.adjoint (p.pos i)) k
    m.left.right (r.level.sub (Word.int _ 1)) r.last
  have b₀ := (Stored.member mid (r.level.mod p.read)).word r.last (r.first.min a₀)
  have last := (readFloor p (fun i => (c i).high.adjoint (p.pos i)) (u.lastSize p)
    m.right.left.right x b₀).eq fun i => (l i).ordinary.backHigh (p.pos _) (c i)
      (h i) (l i).valid.1.all (l i).valid.1.1 (y i)
  apply first.read.save δ
  intro E e low
  have t : Word δ E (fun i => adj (P i) (a i).duo.f (y i)) := ⟨low,first.small.atCtx e⟩
  have base := (t.le (r.first.atCtx e)).word (r.level.atCtx e) (x.atCtx e)
  let f := fun i (_ : Int) => if adj (P i) (a i).duo.f (y i) ≤ adj (P i) (b i).duo.f (y i)
    then floorOut (P i) (b i).duo.f (y i) else y i
  have lev := sampleRead (base:=f) (p.atCtx e) (fun i => (l i).valid.1.1)
    (fun i => (c i).base.adjoint (p.pos i)) (m.left.left.atCtx e) (k.atCtx e) t base
  exact low.both ((last.read.atCtx e).both (lev.eq (y:=fun i => floorOut (P i) (a i).duo.f (y i))
    (fun i => (l i).ordinary.fast.advance (p.pos i) (c i).base (h i).base (l i).valid.1.1 (y i))).read)

end Two.Machine
