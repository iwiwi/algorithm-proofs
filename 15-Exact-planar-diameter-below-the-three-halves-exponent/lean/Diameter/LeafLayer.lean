module

public import Diameter.TinyFamilies

@[expose] public section

/-!
# The last layer as a batch of compact parent computations
-/

namespace Diameter.Carve

open Planar.QCircuit Opening

variable {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {n h f k z t R N H L D r d P C : Nat} {o : Origin G}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {a : Sizes}
  {g : Layer G}

variable (S : G.Sphere face n h f) (I : Index o.Point N) (bonus : Reward o.Point)
  (op : space n h f k)

variable [DecidableEq o.Point] [Inhabited o.Point]

def leafGroup (w : Group G) : Meter (Records o.Point) :=
  let q := Compact.make S o w.parent op
  let ds := Tiny.pack o w.children k
  (q.out.leaves I bonus ds.out).add (q.work+ds.work+5)

def leafLayer (g : Layer G) := Wide.gather g (leafGroup S I bonus op)

variable {bonus}

def LeafLimits (g : Layer G) (o : Origin G) (face : Y → F)
    (n h f k N H z t R P C : Nat) :=
  ∀ w ∈ g, w.parent.p.h+Live.cap w.parent < 2^k ∧
    ∀ q : Compact w.parent face n o k,
      Compact.fee w.parent n h f k H + 1 + 5 + (Injection.fee q.vs.n N k+4+1) ≤ P ∧
      2+Tiny.makePrice z k + (3+q.searchLeafFee z t R+q.vs.n) + q.vs.n ≤ C

theorem leafGroup_spec (data : Costs o δ bonus a ht n h) (cap : N ≤ 2^k)
    (big : n+h+f+1 ≤ H) (pad : h+h < 2^k)
    (all : Tiny.World o.original (Tiny.pack o (children g) k).out)
    (div : Refines z L d D g) (wide : L*Layout.side z+1 ≤ t)
    (lim : LeafLimits g o face n h f k N H z t (Tiny.radius z a.W) P C)
    {w : Group G} (m : w ∈ g) :
    let u := leafGroup S I bonus op w
    Records.Valid (score δ bonus) u.out (within w.parent) ∧
    expense u ≤ P+C*w.children.length := by
  let q := Compact.make S o w.parent op
  let b := Tiny.pack o w.children k
  have size (x) (e : x ∈ w.children) : x.p.h ≤ z ∧ x.p.marks+1 ≤ t :=
    ⟨((div w m).target _ e).1.1,Nat.le_trans
      (Nat.add_le_add_right ((div w m).target _ e).1.2 1) wide⟩
  have sub : w.children ⊆ children g := fun _ p => List.mem_flatMap.mpr ⟨_,m,p⟩
  have cover := Tiny.leaf_cover S pad data.grade size (div _ m).members sub
  obtain ⟨legal,c,l⟩ := q.out.leaves_spec S I bonus all data.metric data.faith (lim w m).1 cap cover
  have y : q.work ≤ Compact.fee w.parent n h f k H := Compact.bill S op big
  have x : b.work ≤ 1+(2+Tiny.makePrice z k)*w.children.length :=
    Tiny.pack_cost S pad (fun i h => (size _ h).1)
  have len : (Tiny.pack o w.children k).out.length = w.children.length := Wide.size ..
  obtain ⟨a₀,a₁⟩ := (lim w m).2 q.out
  have v := Nat.mul_le_mul_right w.children.length a₁
  rw [Nat.add_mul,Nat.add_mul] at v
  rw [len] at c l
  unfold Compact.leavesPrice at c
  refine ⟨legal,?_⟩
  change q.work+b.work+5+(q.out.leaves I bonus b.out).work+(q.out.leaves I bonus b.out).out.length ≤ _
  dsimp only [b] at *
  omega

theorem leafLayer_spec (data : Costs o δ bonus a ht n h) (cap : N ≤ 2^k)
    (big : n+h+f+1 ≤ H) (pad : h+h < 2^k)
    (all : Tiny.World o.original (Tiny.pack o (children g) k).out)
    (div : Refines z L d D g) (wide : L*Layout.side z+1 ≤ t)
    (lim : LeafLimits g o face n h f k N H z t (Tiny.radius z a.W) P C) :
    let u := leafLayer S I bonus op g
    Records.Valid (score δ bonus) u.out (present (parents g)) ∧
      expense u ≤ gatherFee P C (parents g).length (children g).length :=
  layer_bound (fun _ m => leafGroup_spec S I op data cap big pad all div wide lim m)

end Diameter.Carve
