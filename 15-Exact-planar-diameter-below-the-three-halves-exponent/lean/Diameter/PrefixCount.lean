module

public import Diameter.PrefixOrder
public import Diameter.Profiles

@[expose] public section

/-!
# The batch bound on prefix cache entries

This is a counting argument only. Neither the representatives in this
proof nor the set of allowable prefixes are part of the search input.
-/

namespace Diameter.Trace

variable {X : Type}

theorem representatives (xs : List X) (bit : X → Nat → Bool) (k : Nat) :
    ∃ ys, ys ⊆ xs ∧ Distinct bit k ys ∧ ∀ x ∈ xs, ∃ y ∈ ys, Agree bit k x y := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp [Distinct],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,sub,d,all⟩ := ih
    by_cases hit : ∃ y ∈ ys, Agree bit k x y
    · refine ⟨ys,fun _ m => List.mem_cons_of_mem _ (sub m),d,?_⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact hit
      exact all z m
    · refine ⟨x::ys,List.cons_subset_cons _ sub,?_,?_⟩
      · exact List.pairwise_cons.mpr ⟨fun y m e => hit ⟨y,m,e⟩,d⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self,fun _ _ => rfl⟩
      obtain ⟨y,h,e⟩ := all z m
      exact ⟨y,List.mem_cons_of_mem _ h,e⟩

end Diameter.Trace

namespace Diameter.Search.Memo

open Planar.QCircuit

variable {X V D F : Type} {A : Layout V D} {face : D → F} {v h f k n m R : Nat}
  {G : Graph V} {δ : V → V → Int} {goals : List X} {d : X → Nat → Int} {b : Block}
  {bit : X → Nat → Bool}

def Allowed (b : Block) (n : Nat) (d : Nat → Int) (entries : List (List Bid)) :=
  ∀ xs, History d n xs → relative (restrict b xs) ∈ entries

def cap (b : Block) (k : Nat) := (k+1)^3 * (2*b.length+1)

theorem prefix_bound (dim : Trace.Dim bit goals k 3)
    (same : ∀ x ∈ goals, ∀ y ∈ goals, Trace.Agree bit k x y → ∃ t, Translate b (d x) (d y) t)
    (n : Nat) :
    ∃ entries, entries.length ≤ cap b k ∧ ∀ x ∈ goals, Allowed b n (d x) entries := by
  classical
  obtain ⟨reps,sub,nd,cover⟩ := Trace.representatives goals bit k
  have few := Trace.bound (dim.sub sub) nd
  let can (y : X) (r : Nat) (z : List Bid) :=
    ∃ x ∈ goals, Trace.Agree bit k x y ∧ ∃ xs,
      History (d x) n xs ∧ (restrict b xs).length = r ∧ relative (restrict b xs) = z
  let pick (y : X) (r : Nat) := if e : ∃ z, can y r z then e.choose else []
  let levels := List.range (2*b.length+1)
  refine ⟨reps.flatMap (fun y => levels.map (pick y)),?_,?_⟩
  · have length (rs : List X) : (rs.flatMap (fun y => levels.map (pick y))).length =
        rs.length*(2*b.length+1) := by
      induction rs with
      | nil => simp
      | cons y rs ih =>
        rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
          Nat.succ_mul rs.length (2*b.length+1),Nat.add_comm]
        simp [levels]
    rw [length]
    exact Nat.mul_le_mul_right _ few
  intro x mx xs hx
  let r := (restrict b xs).length
  have inLevel : r ∈ levels := List.mem_range.mpr (Nat.lt_succ_of_le (restrict_length hx.1.1 b))
  obtain ⟨y,my,eq⟩ := cover x mx
  have ex : ∃ z, can y r z := ⟨_,x,mx,eq,xs,hx,rfl,rfl⟩
  refine List.mem_flatMap.mpr ⟨y,my,List.mem_map.mpr ⟨r,inLevel,?_⟩⟩
  change pick y r = _
  rw [show pick y r = ex.choose by simp [pick,ex]]
  obtain ⟨x',mx',eq',ys,hy,e,r'⟩ := ex.choose_spec
  obtain ⟨t,shift⟩ := same x' mx' x mx (fun i h => (eq' _ h).trans (eq _ h).symm)
  exact r'.symm.trans (relative_same hy hx shift e)

structure ProfilesOn (b : Block) (goals : List X) (d : X → Nat → Int)
    (δ : V → V → Int) (center : X → V) (site : Nat → V) (m R : Nat) : Prop where
  close : ∀ j, j < m → ∀ x ∈ goals, (Profiles.relative δ center site x j).natAbs ≤ R
  readout : ∀ u, Touch b u → ∃ j, j < m ∧ ∀ x ∈ goals,
    d x u = δ (center x) (site j) + 1

theorem planar_bound {center : X → V} {site : Nat → V}
    (sphere : A.Sphere face v h f) (δok : Realizes G δ) (draw : Drawn G A)
    (ok : ProfilesOn b goals d δ center site m R) (n : Nat) :
    ∃ entries, entries.length ≤ cap b (m*Profiles.length R) ∧
      ∀ x ∈ goals, Allowed b n (d x) entries := by
  apply prefix_bound (Profiles.dimension sphere δok draw goals center site R m)
  intro x mx y my a
  have eq := Profiles.recover (x:=x) (y:=y) (m:=m) (R:=R)
    (v:=Profiles.relative δ center site)
    (fun j h => ok.close j h _ mx) (fun j h => ok.close j h _ my) a
  refine ⟨δ (center y) (site 0) - δ (center x) (site 0),?_⟩
  intro u hu
  obtain ⟨j,hj,e⟩ := ok.readout _ hu
  have := eq _ hj
  unfold Profiles.relative at this
  rw [e _ mx,e _ my]
  omega

end Diameter.Search.Memo
