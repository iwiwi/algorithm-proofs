module

public import Diameter.TerminalBatch

@[expose] public section

/-!
# Applying the terminal search to planar profiles

The certificate in this theorem is a property of the graph and its
local cliques. It exposes no computation to the program. In particular,
neither the true distances nor any trace information is needed to
decide when to allocate a cache entry.
-/

namespace Diameter.Search.Memo

open Engine Planar.QCircuit Planar.Credit

variable {V D F : Type} {A : Layout V D} {face : D → F} {v h f : Nat}
  {G : Graph V} {δ : V → V → Int} {center : Input → V}
  {fixed n H m K W w k R : Nat} {g : Network} {qs : List Input}
  {d : Input → Nat → Int}

def maxEntries (m k R : Nat) := (k*Profiles.length R+1)^3*(2*m+1)

theorem families (sphere : A.Sphere face v h f) (δok : Realizes G δ) (draw : Drawn G A)
    (n : Nat) (len : ∀ j, j < fixed → (g j).length ≤ m)
    (profile : ∀ j, j < fixed → ∃ site, ProfilesOn (g j) qs d δ center site k R) :
    ∃ sets : Nat → List (List Bid), ∀ j, j < fixed →
      (sets j).length ≤ maxEntries m k R ∧ ∀ q ∈ qs, Allowed (g j) n (d q) (sets j) := by
  have get (j : Nat) : ∃ z : List (List Bid), j < fixed →
      z.length ≤ maxEntries m k R ∧ ∀ q ∈ qs, Allowed (g j) n (d q) z := by
    by_cases ok : j < fixed
    · obtain ⟨site,p⟩ := profile j ok
      obtain ⟨z,b,a⟩ := planar_bound sphere δok draw p n
      have size := len j ok
      exact ⟨z,fun _ => ⟨Nat.le_trans b (Nat.mul_le_mul_left _ (by omega)),a⟩⟩
    exact ⟨[],fun e => (ok e).elim⟩
  exact ⟨fun j => (get j).choose,fun j => (get j).choose_spec⟩

structure PlanarData (fixed n H m k R W : Nat) (g : Network)
    (qs : List Input) (d : Input → Nat → Int) (δ : V → V → Int) (center : Input → V) : Prop where
  indexed : ∀ q ∈ qs, Indexed (load q.blocks) q.incidence H n
  shared : ∀ q ∈ qs, ∀ j, j < fixed → load q.blocks j = g j
  len : ∀ j, j < fixed → (g j).length ≤ m
  seeds : ∀ q ∈ qs, ∀ j, j < 2^H → ¬j < fixed → (load q.blocks j).length ≤ 1
  short : ∀ q ∈ qs, ∀ v, v ≤ n → Shortest (relation (load q.blocks)) n v (d q v)
  arcs : ∀ q ∈ qs, ∀ j, ∀ e ∈ load q.blocks j, e.src ≤ n ∧ e.dst ≤ n ∧
    0 ≤ e.cost ∧ (e.cost = 0 → e.src ≤ e.dst)
  prices : ∀ q ∈ qs, ∀ u, u ≤ n → (d q u).natAbs ≤ W
  profile : ∀ j, j < fixed → ∃ site, ProfilesOn (g j) qs d δ center site k R

theorem planar_batch (sphere : A.Sphere face v h f) (δok : Realizes G δ) (draw : Drawn G A)
    (data : PlanarData fixed n H m k R W g qs d δ center)
    (room : Room n w (maxEntries m k R) W) :
    let r := execute fixed n H qs
    Answers n d qs r.out.results ∧
    r.work ≤ 1+total (expense n H w) qs + fixed*(missPrice m*maxEntries m k R) := by
  obtain ⟨sets,few⟩ := families sphere δok draw n data.len data.profile
  apply execute_spec (g:=g) (sets:=sets) (W:=W)
  refine ⟨fun j _ h => (few j h).1,data.indexed,?_,data.shared,?_⟩
  · intro q hq
    have e := data.arcs q hq
    exact from_distances (data.short q hq)
      (fun j a m => ⟨(e j a m).1,(e j a m).2.1⟩)
      (fun j a m => (e j a m).2.2.1) (fun j a m => (e j a m).2.2.2)
  · intro q hq
    refine ⟨?_,data.seeds q hq,data.prices q hq,room⟩
    intro j _ hj
    rw [data.shared _ hq _ hj]
    exact ⟨data.len j hj,(few j hj).1,(few j hj).2 q hq⟩

end Diameter.Search.Memo
