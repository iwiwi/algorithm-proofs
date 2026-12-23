module

public import Diameter.Relabel

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit Climb Meter Positions

variable {V D : Type} {A : Layout V D} {w : D → Int} {order : D → Nat}
  {P : Paths A w order} {I : Instance V D} {K : V → Nat}
  {s x y : V} {R : Positions.Table} {k i n : Nat}

def writeLabels : List Bid → Meter (Trie Int)
  | [] => ⟨.empty,1⟩
  | x::xs => (writeLabels xs).next (fun t => t.put x.dst x.cost)

variable {bs : List Bid} {d : Nat → Int}

theorem labels_cost (cap : n < 2^k) (right : ∀ x ∈ bs, x.dst ≤ n) :
    (writeLabels bs).work ≤ 1+bs.length*(k+2) := by
  induction bs with
  | nil => simp [writeLabels]
  | cons b bs ih =>
    have := ih (fun _ m => right _ (.tail _ m))
    have := (writeLabels bs).out.put_cost b.cost (Nat.lt_of_le_of_lt (right _ (.head _)) cap)
    rw [writeLabels,Meter.next_work,List.length_cons,Nat.succ_mul bs.length]
    omega

theorem labels_value (ok : ∀ b ∈ bs, b.cost = d b.dst) (m : i ∈ bs.map Bid.dst) :
    ((writeLabels bs).out.key i).out = d i := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rw [writeLabels,Meter.next_out,Trie.key_put]
    split
    next eq => rw [eq]; exact ok _ (.head _)
    next ne => exact ih (fun _ u => ok _ (.tail _ u)) ((List.mem_cons.mp m).resolve_left ne)

abbrev Prices (V : Type) := V → Meter (Option Int)

def lookup (K : V → Nat) (R : Positions.Table) (t : Trie Int) (x : V) : Meter (Option Int) :=
  let i := find K R x
  let u := t.key (i.out.getD 0)
  ⟨if i.out.isSome then some u.out else none,i.work+u.work+2⟩

structure Accurate (P : Paths A w order) (I : Instance V D) (s : V)
    (k : Nat) (prices : Prices V) : Prop where
  defined : ∀ x, Present I s x → (prices x).out = some (P.dist s x)
  absent : ∀ x, ¬Present I s x → (prices x).out = none
  time : ∀ x, (prices x).work ≤ 2*k+4

theorem costOfPrices (key : Keys K k) (r : Ranks K R (I.nodes++[s]))
    (cap : I.nodes.length < 2^k) (t : Trie Int) (x : V) :
    (lookup K R t x).work ≤ 2*k+4 := by
  have small : (find K R x).out.getD 0 < 2^k := by
    cases e : (find K R x).out with
    | none => exact Nat.two_pow_pos _
    | some j =>
      have h := r.lt e
      rw [List.length_append,List.length_singleton] at h
      exact show j < 2^k by omega
  have := t.key_cost small
  have := find_cost key R x
  dsimp only [lookup]
  omega

theorem known (key : Keys K k) (r : Ranks K R (I.nodes++[s]))
    (cap : I.nodes.length < 2^k)
    (perm : (bs.map Bid.dst).Perm (List.range (I.nodes.length+1)))
    (ok : ∀ b ∈ bs, b.cost = potential P I s b.dst) :
    Accurate P I s k (lookup K R (writeLabels bs).out) := by
  refine ⟨?_,?_,costOfPrices key r cap _⟩
  · intro x m
    obtain ⟨j,h⟩ := (r.exists (x:=x)).mpr (by simpa [Present,or_comm] using m)
    have hit : j ∈ bs.map Bid.dst :=
      perm.mem_iff.mpr (List.mem_range.mpr (by simpa using r.lt h))
    simp only [lookup,h,Option.isSome_some,Option.getD_some,↓reduceIte,labels_value ok hit,
      potential,vertex,r.inv h]
  intro x m
  have miss : (find K R x).out = none := by
    cases e : (find K R x).out with
    | none => rfl
    | some j => exact (m (by simpa [Present,or_comm] using r.mem e)).elim
  simp [lookup,miss]

/-- In a local search the selected leaf alone is included. -/
def distances (K : V → Nat) (I : Instance V D) (s : V) (k : Nat) :
    Meter (Prices V) :=
  let rank := build K 0 (I.nodes++[s])
  let es := project K rank.out I
  let d := Search.Flat.solve es.out I.nodes.length k
  let t := writeLabels d.out
  ⟨lookup K rank.out t.out,3*I.nodes.length+4+rank.work+es.work+d.work+t.work⟩

theorem distances_spec (key : Keys K k) (simple : Simple (A:=A) I) (now : Preserves P s I)
    (room : I.arcs.length < 2^k) :
    let d := distances K I s k
    Accurate P I s k d.out ∧ d.work ≤ (60*k+230)*(I.arcs.length+1) := by
  have sz := simple.size now
  let R := (build K 0 (I.nodes++[s])).out
  have r : Ranks K R (I.nodes++[s]) := ranked key simple now
  have cap : I.nodes.length < 2^k := by omega
  have es : (project K R I).out.length ≤ I.arcs.length := gather_len _ _
  obtain ⟨perm,hit,cost⟩ := Search.Flat.solve_spec (local_exact r now) cap
    (Nat.le_trans es (Nat.le_of_lt room))
  have bs := perm.length_eq
  rw [List.length_map,List.length_range] at bs
  have work := labels_cost (bs := (Search.Flat.solve (project K R I).out I.nodes.length k).out)
    cap (by
      intro b m
      have := List.mem_range.mp (perm.subset (List.mem_map.mpr ⟨b,m,rfl⟩))
      omega)
  rw [bs] at work
  have first := build_cost key 0 (I.nodes++[s])
  rw [List.length_append,List.length_singleton] at first
  have scan := project_fee key R I
  have total := Nat.le_trans cost (Nat.mul_le_mul_left _ (show
    (project K R I).out.length+(I.nodes.length+1) ≤ 2*(I.arcs.length+1) by omega))
  have A1 := Nat.le_trans first (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 1)) 1)
  have A2 := Nat.le_trans work (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 1)) 1)
  refine ⟨known key r cap perm hit,?_⟩
  dsimp only [distances]
  simp only [R,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm k 2 I.arcs.length,Nat.mul_comm I.arcs.length k,
    Nat.mul_left_comm I.arcs.length 2 k] at A1 A2 total scan ⊢
  omega

end Diameter.Multiple
