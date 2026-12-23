module

public import Diameter.Seeds

@[expose] public section

/-!
# End-to-end guarantee for the indexed terminal search

The only edge condition on a prepared query is equality of its arc
relation to that of the seed arcs and local cliques. Relating a terminal
to a component number needs only its label. The answer includes a
dummy vertex, and a true distance is obtained by subtracting one.
-/

namespace Diameter.Search.Memo

open Engine Planar.QCircuit Planar.Credit

variable {V D I F : Type} {A : Layout V D} {face : D → F} {v h f : Nat}
  {G : Graph V} {H : I → Graph V} {δ : V → V → Int} {z : Division G H}
  {fixed n height m k R W w : Nat} {g : Network} {qs : List Input}
  {goal : Input → V} {Q : Diameter.Quotient z n}

def distances (Q : Diameter.Quotient z n) (δ : V → V → Int) (goal : Input → V) (q : Input) :=
  Q.price (goal q) δ

structure LocalPorts (Q : Diameter.Quotient z n) (b : Block) (k R : Nat)
    (site : Nat → V) : Prop where
  cover : ∀ u, Touch b u → ∃ j, j < k ∧ z.port (site j) ∧ Q.label (site j) = u
  walks : ∀ j, j < k → ∃ a b, Walk G (site 0) (site j) a ∧
    Walk G (site j) (site 0) b ∧ a ≤ R ∧ b ≤ R

structure Listed (Q : Diameter.Quotient z n) (fixed height m k R : Nat)
    (g : Network) (qs : List Input) (goal : Input → V) (δ : V → V → Int) : Prop where
  indexed : ∀ q ∈ qs, Indexed (load q.blocks) q.incidence height n
  edges : ∀ q ∈ qs, ∃ cost, relation (load q.blocks) = Q.seeded cost ∧
    Q.ValidSeed (goal q) cost δ
  shared : ∀ q ∈ qs, ∀ j, j < fixed → load q.blocks j = g j
  size : ∀ j, j < fixed → (g j).length ≤ m
  seed : ∀ q ∈ qs, ∀ j, j < 2^height → ¬j < fixed → (load q.blocks j).length ≤ 1
  ports : ∀ j, j < fixed → ∃ site, LocalPorts Q (g j) k R site

theorem Listed.data (list : Listed Q fixed height m k R g qs goal δ)
    (dist : Realizes G δ) (pos : ∀ x y a, G x y a → 0 ≤ a)
    (bound : ∀ x y, (δ x y).natAbs ≤ W) :
    PlanarData fixed n height m k R (W+1) g qs (distances Q δ goal) δ goal where
  indexed := list.indexed
  shared := list.shared
  len := list.size
  seeds := list.seed
  short q h i hi := by
    obtain ⟨_,e,c⟩ := list.edges _ h
    rw [e]
    exact c.correct dist (fun j => attains_nonnegative (fun x y a e =>
      pos _ _ _ (z.sub j x y a e))) hi
  arcs q h j e he := by
    have edge : relation (load q.blocks) e.src e.dst e.cost := ⟨j,he⟩
    obtain ⟨_,eq,c⟩ := list.edges _ h
    rw [eq] at edge
    exact c.conditions pos edge
  prices q _ i _ := by
    have := bound (goal q) (Q.rep i)
    unfold distances Diameter.Quotient.price
    split <;> omega
  profile j hj := by
    obtain ⟨site,loc⟩ := list.ports _ hj
    refine ⟨site,?_,?_⟩
    · intro u hu x _
      exact Profiles.by_walks dist goal site loc.walks (x:=x) u hu
    · intro u hu
      obtain ⟨r,hr,p,rfl⟩ := loc.cover _ hu
      refine ⟨r,hr,?_⟩
      intro x _
      rw [distances,Q.priced _ dist p,Int.add_comm]

theorem terminal_distances (sphere : A.Sphere face v h f) (dist : Realizes G δ)
    (draw : Drawn G A) (pos : ∀ x y a, G x y a → 0 ≤ a)
    (bound : ∀ x y, (δ x y).natAbs ≤ W)
    (list : Listed Q fixed height m k R g qs goal δ)
    (room : Room n w (maxEntries m k R) (W+1)) :
    let r := execute fixed n height qs
    Answers n (distances Q δ goal) qs r.out.results ∧
    r.work ≤ 1+total (expense n height w) qs + fixed*(missPrice m*maxEntries m k R) :=
  planar_batch sphere dist draw (list.data dist pos bound) room

theorem answer {q : Input} {ys : List Bid} {x : V} (hit : Actual n (distances Q δ goal q) ys)
    (dist : Realizes G δ) (port : z.port x) :
    ∃ a ∈ ys, a.dst = Q.label x ∧ a.cost - 1 = δ (goal q) x := by
  have m := hit.1.symm.subset (List.mem_range.mpr (Nat.lt_succ_of_lt (Q.range _ port)))
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp m
  refine ⟨y,hy,eq,?_⟩
  rw [hit.2 y hy,eq,distances,Q.priced _ dist port]
  omega

end Diameter.Search.Memo
