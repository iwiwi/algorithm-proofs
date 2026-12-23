module

public import Diameter.CloseMap

@[expose] public section

/-!
# A column of exact distances

Search in the reversed list of arcs. The cost includes building
the list, the initial seed and the dense array of results.
-/

namespace Diameter.Seeded

open Planar.QCircuit Cycles

variable {V : Type} {n k : Nat} {es : List (Edge V)} {x y : V} {c : Int}
  {G : Graph V} {I : Index V n}

def backwards (es : List (Edge V)) := es.map (fun e => Edge.mk e.dst e.src e.cost)

theorem flip : net (backwards es) = rev (net es) := by
  funext x y c
  apply propext
  simp only [net,backwards,rev,List.mem_map,Edge.mk.injEq]
  constructor
  · rintro ⟨⟨u,v,w⟩,e,rfl,rfl,rfl⟩
    exact e
  exact fun m => ⟨_,m,rfl,rfl,rfl⟩

def root (I : Index V n) (x : V) : Seed V := fun y =>
  if I.key x = I.key y then some 0 else none

theorem root_eq : root I x y = some c ↔ x = y ∧ c = 0 := by
  unfold root
  split
  next eq => simp [I.inj eq,eq_comm]
  next ne => simp [show x ≠ y from fun e => ne (congrArg _ e)]

theorem rooted : Candidate G (root I x) y c ↔ Walk G x y c := by
  constructor
  · rintro ⟨z,d,l,e,w,rfl⟩
    obtain ⟨rfl,rfl⟩ := root_eq.mp e
    rwa [Int.zero_add]
  exact fun w => ⟨x,0,c,root_eq.mpr ⟨rfl,rfl⟩,w,(Int.zero_add _).symm⟩

theorem prepare (I : Index V n) (x : V) (costs : ∀ a b c, G a b c → 0 ≤ c)
    (hit : ∀ y, ∃ c, Walk G x y c) : Ready G (root I x) :=
  ⟨fun _ _ e => by rw [(root_eq.mp e).2]; exact Int.le_refl _,costs,
    fun y => by obtain ⟨c,q⟩ := hit y; exact ⟨c,rooted.mpr q⟩⟩

def toward (I : Index V n) (es : List (Edge V)) (x : V) (k : Nat) : Meter (Array Int) :=
  (run I (backwards es) (root I x) k).add (3*es.length+2)

def cost (n b k : Nat) := 3*b+2+fee n b k

theorem toward_spec (I : Index V n) (x : V)
    (costs : ∀ a b c, net es a b c → 0 ≤ c)
    (hit : ∀ y, ∃ c, Walk (net es) y x c)
    (cap : n+es.length < 2^k) :
    let z := toward I es x k
    (∀ y, Shortest (net es) y x (read I z.out y)) ∧ z.work ≤ cost n es.length k := by
  have ok : Ready (net (backwards es)) (root I x) := by
    rw [flip]
    exact prepare _ _ (fun a b => costs b a) (fun y => by
      obtain ⟨d,h⟩ := hit y
      exact ⟨d,h.rev⟩)
  have same : (backwards es).length = es.length := List.length_map _
  obtain ⟨h,p⟩ := solve I ok (k:=k) (by omega)
  rw [same] at p
  refine ⟨fun y => ?_,Nat.add_le_add_left p _⟩
  have q := h y
  rw [Best] at q
  simp only [rooted] at q
  have t : Shortest (net (backwards es)) x y _ := q
  rw [flip] at t
  exact t.rev

end Diameter.Seeded
