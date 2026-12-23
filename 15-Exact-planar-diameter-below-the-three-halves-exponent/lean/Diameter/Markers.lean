module

public import Diameter.Angles

@[expose] public section

/-!
# Two permanent markers per candidate incidence

The forward marker is the dart at the head. For the branch of the
first source the reverse marker can be used instead. The markers are
taken in a single tour for each original destination, regardless of
the contractions already performed.
-/

namespace Diameter.PathOrder

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {t : A.Tree} {x : V} {a b u v z s : D} {ord : D → Nat}

theorem sponsor (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (ω : Numbered A ord) (p : Branch t x u a) (q : Branch t x v b)
    (same : A.vertex z = x) (openHead : u = v → rank t s b < rank t s a)
    (eligible : Keep ord u v z) :
    covers (rank t s a) (rank t s z) (rank t s b) ∨
    covers (rank t s a) (rank t s (A.rev z)) (rank t s b) := by
  have pa := p.bounds S start
  have qb := q.bounds S start
  by_cases eq : u = v
  · have wrap := openHead eq
    subst v
    left
    by_cases before : rank t s u < rank t s z
    · have := p.gap S start same before
      unfold covers cyc
      omega
    unfold covers cyc
    omega
  have order := p.before S start q eq
  have distinct : rank t s u ≠ rank t s v := fun k => eq (rank_inj S k)
  have lt : rank t s u < rank t s v → rank t s (A.rev u) < rank t s v :=
    p.gap S start q.atX
  have gt : rank t s v < rank t s u → rank t s (A.rev v) < rank t s u :=
    q.gap S start p.atX
  rcases eligible with bad|first|last|between
  · contradiction
  · subst z
    right
    rcases Nat.lt_or_gt_of_ne distinct with h|h
    · have := lt h; unfold covers cyc; omega
    have := gt h; unfold covers cyc; omega
  · subst z
    left
    rcases Nat.lt_or_gt_of_ne distinct with h|h
    · have := lt h; unfold covers cyc; omega
    have := gt h; unfold covers cyc; omega
  left
  have mid := (angle S start ω p.atX same q.atX).mp between
  rcases mid with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · have := p.gap S start same l
    unfold covers cyc; omega
  · have := gt r
    unfold covers cyc; omega
  have := gt l
  have := p.gap S start same r
  unfold covers cyc; omega

variable {m i j k : Nat}

theorem outer_cyclic (S : A.Sphere face n h f) (L : A.Listing face m) (t : A.Tree) (s : D)
    (ij : i < j) (jk : j < k) (km : k < m) :
    cyc (rank t s (L.atD i)) (rank t s (L.atD j)) (rank t s (L.atD k)) :=
  (rank_cyc S t L.first s _ _ _).mp (.inl
    ⟨outer_less S t L ij (by omega),outer_less S t L jk km⟩)

def Window (t : A.Tree) (L : A.Listing face m) (i j : Nat) (d : D) :=
  rank t L.first (L.atD i) ≤ rank t L.first d ∧
  rank t L.first d ≤ rank t L.first (L.atD j)

theorem charge (S : A.Sphere face n h f) (L : A.Listing face m)
    (start : A.vertex s = t.root) (ω : Numbered A ord)
    (p : Branch t x u (L.atD i)) (q : Branch t x v (L.atD j))
    (ij : i < j) (jm : j < m) (same : A.vertex z = x)
    (openHead : u = v → rank t s (L.atD j) < rank t s (L.atD i))
    (eligible : Keep ord u v z) :
    Window t L i j z ∨ Window t L i j (A.rev z) := by
  have h := sponsor S start ω p q same openHead eligible
  have border := outer_less S t L ij jm
  have eq (d : D) : covers (rank t s (L.atD i)) (rank t s d) (rank t s (L.atD j)) ↔
      Window t L i j d := (reroot S t s L.first _ _ _).trans (covers_linear border)
  rwa [←eq,←eq]

theorem Window.disjoint {l : Nat} {L : A.Listing face m} {d : D}
    (a : Window t L i j d) (b : Window t L k l d) (S : A.Sphere face n h f)
    (jk : j < k) (km : k < m) : False := by
  have := outer_less S t L jk km
  unfold Window at *
  omega

theorem at_most_two {l : Nat} {L : A.Listing face m} {d : D}
    (S : A.Sphere face n h f) (_ij : i < j) (jk : j < k) (kl : k < l)
    {a b : Nat} (la : l < a) (ab : a < b) (bm : b < m)
    (one : Window t L i j d ∨ Window t L i j (A.rev d))
    (two : Window t L k l d ∨ Window t L k l (A.rev d))
    (three : Window t L a b d ∨ Window t L a b (A.rev d)) : False := by
  rcases one with h|h <;> rcases two with g|g
  · exact h.disjoint g S jk (by omega)
  · exact three.elim (fun q => h.disjoint q S (by omega) (by omega))
      (fun q => g.disjoint q S la (by omega))
  · exact three.elim (fun q => g.disjoint q S la (by omega))
      (fun q => h.disjoint q S (by omega) (by omega))
  exact h.disjoint g S jk (by omega)

end Diameter.PathOrder
