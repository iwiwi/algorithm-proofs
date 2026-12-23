module

public import Diameter.Branches

@[expose] public section

namespace Diameter.PathOrder

open Planar.QCircuit Planar.Target Planar.QFace

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {t : A.Tree} {x : V} {a b c d e u v z s g : D} {ord : D → Nat}

def Numbered (A : Layout V D) (ord : D → Nat) :=
  ∀ x, ∃ g, A.vertex g = x ∧ ∀ d, A.vertex d = x → ord d = offset A.rot g d

theorem angle (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (ω : Numbered A ord) (l : A.vertex u = x) (m : A.vertex z = x) (r : A.vertex v = x) :
    cyc (ord u) (ord z) (ord v) ↔ cyc (rank t s u) (rank t s z) (rank t s v) := by
  by_cases ne : u = z
  · subst u; unfold cyc; omega
  obtain ⟨g,hg,e⟩ := ω x
  have base := first_at S.toValid start x
  rw [e _ l,e _ m,e _ r,offset_cyc S.stars (hg.trans l.symm) (hg.trans m.symm)
    (hg.trans r.symm) ne,←offset_cyc S.stars (base.trans l.symm)
    (base.trans m.symm) (base.trans r.symm) ne]
  exact cyc_iff (star_less S start l m) (star_less S start m r) (star_less S start r l)

/-- At a nonroot split the stem to the destination is the parent
dart. It is visited after both outgoing child branches. -/
theorem split_test (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (ω : Numbered A ord) (p : Branch t x u a) (q : Branch t x v b)
    (diff : u ≠ v) (ne : x ≠ t.root) :
    cyc (ord (t.pick x)) (ord u) (ord v) ↔ rank t s a < rank t s b := by
  have earlier {d y} (k : Branch t x d y) : rank t s d < rank t s (t.pick x) := by
    have eq : t.Under x (A.vertex d) := by rw [k.atX]; exact .self
    have le := (inside_bounds S start ne eq).2
    have notSame : rank t s d ≠ rank t s (t.pick x) := by
      intro h
      have id := rank_inj S h
      have up := t.up_pick ne
      exact t.opposite up (by rw [←id]; exact k.up)
    omega
  rw [angle S start ω (t.origin x) p.atX q.atX,←p.before S start q diff]
  have := earlier p
  have := earlier q
  unfold cyc
  omega

def covers (l i r : Nat) := i = l ∨ i = r ∨ cyc l i r

theorem reroot (S : A.Sphere face n h f) (t : A.Tree) (s g a b c : D) :
    covers (rank t s a) (rank t s b) (rank t s c) ↔
    covers (rank t g a) (rank t g b) (rank t g c) := by
  have same (d e) : rank t s d = rank t s e ↔ rank t g d = rank t g e :=
    ⟨fun h => congrArg _ (rank_inj S h),fun h => congrArg _ (rank_inj S h)⟩
  rw [covers,covers,rank_cyc S t s g,same,same]

theorem covers_linear {i j k : Nat} (lt : i < k) :
    covers i j k ↔ i ≤ j ∧ j ≤ k := by unfold covers cyc; omega

def Keep (ord : D → Nat) (u v z : D) :=
  u = v ∨ z = u ∨ z = v ∨ cyc (ord u) (ord z) (ord v)

theorem keeps (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (ω : Numbered A ord) (p : Branch t x u a) (q : Branch t x v b)
    (mid : Branch t x z c) (hit : cyc (rank t s a) (rank t s c) (rank t s b)) :
    Keep ord u v z := by
  by_cases eq : u = v
  · exact .inl eq
  rw [Keep,angle S start ω p.atX mid.atX q.atX]
  exact .inr (p.circular S start q mid eq hit)

/-- If the endpoint leaves belong to the same branch and occur in
linear order, every intervening leaf has the same first step. -/
theorem locks (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (p : Branch t x u a) (q : Branch t x u b)
    (mid : Branch t x z c) (hit : cyc (rank t s a) (rank t s c) (rank t s b))
    (forward : rank t s a < rank t s b) : z = u := by
  unfold cyc at hit
  exact p.single S start q mid (by omega) (by omega)

end Diameter.PathOrder
