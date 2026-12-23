module

public import Diameter.Forest

@[expose] public section

/-!
# A hierarchy for an arbitrary decreasing list of scales

The work bound counts materialization and concatenation, even if
an entire level is already small enough to be passed through.
-/

namespace Diameter.Carve

open Planar.QCircuit

variable {X Y : Type} {G : Layout X Y} {u : Patch G} {k s r L M d : Nat}
  {xs : List (Patch G)} {g : Layer G} {rs : List Nat}

structure Budget (u : Patch G) (r L d M k : Nat) (xs : List (Patch G)) : Prop where
  family : Family u xs
  words : Room k xs
  pieces : ∀ v ∈ xs, Ready r L v ∧ v.p.holes ≤ u.p.holes+d
  funds : sumOf (credit r L d) xs ≤ M
  length : r*xs.length ≤ (d+1)*M

theorem Budget.total (b : Budget u r L d M k xs) (live : 1024*d < L) :
    sumOf (fun x => x.p.h) xs ≤ M := by
  refine Nat.le_trans ?_ b.funds
  clear b
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sumOf_cons,sumOf_cons]
    exact Nat.add_le_add (credit_size live) ih

theorem priced (e : r ≤ s) :
    sumOf (credit r L d) xs ≤ sumOf (credit s L d) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sumOf_cons,sumOf_cons]
    exact Nat.add_le_add (lower_scale e) ih

theorem Budget.advance (b : Budget u s L d M k (parents g)) (e : r ≤ s)
    (a : Refines r L d (height k) g) (w : Room k (children g)) :
    Budget u r L (d + height k) M k (children g) := by
  obtain ⟨c,n⟩ := a.bounds
  have p := Nat.le_trans (priced e) b.funds
  refine ⟨a.inheritAll b.family,w,?_,Nat.le_trans c p,?_⟩
  · intro v m
    obtain ⟨z,t,j⟩ := List.mem_flatMap.mp m
    obtain ⟨ready,_,few⟩ := (a z t).target v j
    have := (b.pieces z.parent (List.mem_map.mpr ⟨_,t,rfl⟩)).2
    exact ⟨ready,by omega⟩
  have old := Nat.le_trans (Nat.mul_le_mul_right _ e) b.length
  have paid := Nat.mul_le_mul_left (height k) p
  rw [show d+height k+1 = d+1+height k by omega,Nat.add_mul]
  exact Nat.le_trans n (Nat.add_le_add old paid)

def materialize (L k : Nat) : List Nat → List (Patch G) → Meter (List (Layer G))
  | [], _ => ⟨[],1⟩
  | r::rs, xs =>
    let t := build r L k xs
    let q := materialize L k rs t.out.2
    ⟨t.out.1::q.out,t.work+q.work+3⟩

inductive Chain (u : Patch G) (L M k : Nat) :
    Nat → Nat → List (Patch G) → List Nat → List (Layer G) → Prop
  | nil {s d : Nat} {xs : List (Patch G)} : Budget u s L d M k xs → Chain u L M k s d xs [] []
  | cons {s r d : Nat} {g : Layer G} {rs : List Nat} {gs : List (Layer G)} :
      Budget u s L d M k (parents g) → r ≤ s → Refines r L d (height k) g →
      Chain u L M k r (d+height k) (children g) rs gs →
      Chain u L M k s d (parents g) (r::rs) (g::gs)

def Decreases (L : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | s, r::rs => r ≤ s ∧ Scale r L ∧ Decreases L r rs

theorem materialize_spec (b : Budget u s L d M k xs) (seq : Decreases L s rs)
    (live : 1024*(d+rs.length * height k) < L) :
    let t := materialize L k rs xs
    Chain u L M k s d xs rs t.out ∧
    t.work ≤ 1+rs.length*(4+layerRate k*M) := by
  induction rs generalizing s d xs with
  | nil => exact ⟨.nil b,Nat.le_add_right ..⟩
  | cons r rs ih =>
    obtain ⟨e,a,q⟩ := seq
    rw [List.length_cons,Nat.succ_mul rs.length] at live
    obtain ⟨p,c,t,w,v⟩ := build_spec a b.words (d:=d) (by omega)
    have be : Budget u s L d M k (parents (build r L k xs).out.1) := by rwa [p]
    have next := be.advance e t (by rw [c]; exact w)
    rw [c] at next
    obtain ⟨tail,z⟩ := ih next q (by omega)
    rw [materialize,List.length_cons,Nat.succ_mul rs.length]
    constructor
    · rw [←c] at tail
      have h := Chain.cons be e t tail
      rw [p,c] at h
      exact h
    dsimp only
    have bill := Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.le_trans (priced e) b.funds)) _)
    omega

def full (u : Patch G) (rs : List Nat) (L k : Nat) := materialize L k rs [u]

def allowance (n L : Nat) := L*(L*n)

theorem full_spec (empty : u.p.marks = 0) (room : 7*u.p.h+2 < 2^k)
    (seq : Decreases L u.p.h rs) (live : 1024*(rs.length*height k) < L) :
    let t := full u rs L k
    Chain u L (allowance u.p.h L) k u.p.h 0 [u] rs t.out ∧
    t.work ≤ 1+rs.length*(4+layerRate k * allowance u.p.h L) := by
  have pos : 0 < L := by omega
  apply materialize_spec _ seq (by omega)
  refine ⟨.single _,?_,?_,?_,?_⟩
  · intro v h; obtain rfl := List.mem_singleton.mp h; exact room
  · intro v h; obtain rfl := List.mem_singleton.mp h; simp [Ready,empty]
  · simp [credit,mass,empty,allowance]
  simpa [allowance] using Nat.le_trans (Nat.le_mul_of_pos_left u.p.h pos)
    (Nat.le_mul_of_pos_left _ pos)

end Diameter.Carve
