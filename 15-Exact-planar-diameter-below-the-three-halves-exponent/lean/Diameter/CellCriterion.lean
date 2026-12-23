module

public import Diameter.CellSearch
public import Diameter.Voronoi
public import Diameter.Exterior

@[expose] public section

/-!
# What a successful cell search certifies

The distances of the diagram are from fan vertices. Neighbor tests
may use a superset of the actual neighbors. The certificate below
only requires coverage of the columns of all actual neighbors, and
the weights and ownership of the tested columns.
-/

namespace Diameter.Envelope

open Planar.QCircuit

def penalty (i j : Nat) : Int := if j < i then 1 else 0

theorem ahead_iff {a b : Int} {i j : Nat} (ne : i ≠ j) :
    Ahead i j a b ↔ a + penalty i j ≤ b := by
  unfold Ahead penalty
  split <;> omega

variable {V D : Type} {site : Nat → V} {live : Nat → Prop} {δ : V → V → Int}
  {G : Graph V} {A : Layout V D} {C : Cells δ site live}
  {a : Trial} {p : Patterns} {qs : List Question} {i x : Nat}

/-- Cover a list of competitor blocks by disjoint small block tests.
Each absolute weight is an initial value plus an indexed pattern. -/
structure TestCover (C : Cells δ site live) (A : Layout V D)
    (i : Nat) (p : Patterns) (a : Trial) (qs : List Question)
    (row : Nat → V) (owner : Nat → Nat) (weights : Nat → Int) : Prop where
  anchor : ∀ x, x < a.count → δ (site i) (row x) = 1+a.score x
  legal : ∀ q ∈ qs, ∀ j, q.block.lo ≤ j → j ≤ q.block.hi →
    live (owner j) ∧ i ≠ owner j
  lower : ∀ x, x < a.count → ∀ q ∈ qs, ∀ j, q.block.lo ≤ j → j ≤ q.block.hi →
    δ (site (owner j)) (row x) ≤ 1 + weights j + a.dist x j
  witness : ∀ x, x < a.count → ∀ k, C.Neighbor A i k →
    ∃ q ∈ qs, ∃ j, q.block.lo ≤ j ∧ j ≤ q.block.hi ∧ owner j = k ∧
      δ (site k) (row x) = 1 + weights j + a.dist x j
  adjust : ∀ q ∈ qs, ∀ j, q.block.lo ≤ j → j ≤ q.block.hi →
    p.value q.block q.name j - q.bound = weights j - penalty i (owner j)

variable {row : Nat → V} {owner : Nat → Nat} {weights : Nat → Int}

theorem member_iff (dist : Realizes G δ) (draw : Drawn G A) (active : C.color (site i) = i)
    (cover : TestCover C A i p a qs row owner weights) (hx : x < a.count) :
    (∀ q ∈ qs, p.pass a.f q x) ↔ C.color (row x) = i := by
  constructor
  · intro all
    apply (C.via_neighbors dist draw active _).mpr
    intro k adj
    obtain ⟨q,m,j,l,r,rfl,w⟩ := cover.witness x hx k adj
    apply (ahead_iff adj.1).mpr
    have := cover.adjust q m j l r
    have pass := all q m j l r
    have := cover.anchor x hx
    unfold Trial.f at pass
    omega
  · intro win q m j l r
    obtain ⟨other,ne⟩ := cover.legal q m j l r
    have := (ahead_iff ne).mp (C.beats win other ne)
    have := cover.adjust q m j l r
    have := cover.anchor x hx
    have := cover.lower x hx q m j l r
    unfold Trial.f
    omega

/-- A complete disk calculation for one prepared list of rows. -/
theorem witness_iff {s : Shared} {book : Book} {dict : Array Dictionary}
    {maxNames : Nat} {zs : List Slice}
    (dist : Realizes G δ) (draw : Drawn G A) (active : C.color (site i) = i)
    (cover : TestCover C A i p a qs row owner weights)
    (data : Shared.Tables s book dict p maxNames)
    (slices : Slices s book dict p a zs a.count)
    (allowed : ∀ q ∈ qs, p.valid q) (ord : a.Ordered s.width)
    (seq : qs.Pairwise Trial.precedes) :
    let z := call s (a.target+a.pad) a.count zs qs
    (z.out ≠ 0 ↔ ∃ x, x < a.count ∧ C.color (row x) = i ∧
        1 + a.target ≤ δ (site i) (row x) + a.bonus x) ∧
    z.work ≤ charge s a.count zs.length qs.length := by
  obtain ⟨w,c⟩ := call_spec data slices allowed ord seq
  refine ⟨w.found.trans ?_,c⟩
  constructor
  · rintro ⟨x,hx,h,tests⟩
    exact ⟨x,hx,(member_iff dist draw active cover hx).mp tests,by
      rw [cover.anchor x hx]; omega⟩
  · rintro ⟨x,hx,win,value⟩
    rw [cover.anchor x hx] at value
    exact ⟨x,hx,by omega,(member_iff dist draw active cover hx).mpr win⟩

end Diameter.Envelope

namespace Diameter.Cut

variable {V R T : Type} {G P : Graph V} {H : Graph R} {δ : T → T → Int}
  {site : Nat → T} {live : Nat → Prop} {u : V} {j : R} {v : T} {d : Int}

/-- At a target j, each fan score (minus one) is attained by one of the
port copies, and each accessible copy belongs to at least one fan. -/
structure Fans (K : Cut G P H) (δ : T → T → Int) (site : Nat → T) (live : Nat → Prop)
    (u : V) (j : R) (v : T) : Prop where
  attained : ∀ k, live k → ∃ i a b, K.port i ∧ Shortest G u (K.project i) a ∧
    Shortest H i j b ∧ δ (site k) v = 1+a+b
  covered : ∀ i a b, K.port i → Shortest G u (K.project i) a → Shortest H i j b →
    ∃ k, live k ∧ δ (site k) v ≤ 1+a+b

theorem winner_distance {K : Cut G P H} (cells : Cells δ site live)
    (fans : Fans K δ site live u j v) (opt : Attains H) (start : K.core u)
    (outside : ¬K.core (K.project j)) (good : Shortest G u (K.project j) d) :
    δ (site (cells.color v)) v = 1+d := by
  obtain ⟨⟨i,a,b,hi,p,q,dec⟩,lower⟩ := K.last_port opt start outside good
  obtain ⟨k,hk,le⟩ := fans.covered i a b hi p q
  obtain ⟨l,f,g,hl,r,s,eq⟩ := fans.attained _ (cells.selected v)
  have := lower _ _ _ hl r.1 s.1
  by_cases tie : cells.color v = k
  · rw [←tie] at le; omega
  have h := cells.least v k hk tie
  unfold Ahead at h
  omega

end Diameter.Cut
