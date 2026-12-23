module

public import Diameter.Near.Parent

@[expose] public section

/-!
# Budget for all simultaneous edge-distance queries
-/

namespace Diameter.Near

open Planar.QCircuit Planar.Credit Meter

open Analysis Opening Carve
variable {X Y F : Type} {G : Layout X Y} {v : Patch G} {face : Y → F}
  {B n h f k z t R N W M L : Nat} {o : Origin G} {δ : o.Point → o.Point → Int}
  {ht : X → Nat} {xs ds : List (Tiny.Data o.Point)} {g : Layer G}

variable (b : Space B k) (S : G.Sphere face n h f) (size : MapSize B n h f)
  (I : Index o.Point N) (cap : N ≤ 2^k) (op : space n h f k)
  [DecidableEq o.Point] [Inhabited o.Point]

def group (w : Group G) : Meter (Answers o.Point) :=
  let q := Compact.make S o w.parent op
  let ds := Tiny.pack o w.children k
  (table q.out I ds.out).add (q.work+ds.work+5)

omit [DecidableEq o.Point] [Inhabited o.Point] in
include b S size in
theorem costs (q : Compact v face n o k) (num : N ≤ n)
    (port : Power B t (7*Q+5000)) (small : Power B z (14*Q))
    (r : PatchSize B (sideExp low) v) :
    Compact.fee v n h f k (n+h+f+1) + 1 + 5 + (Injection.fee q.vs.n N k+4+1)
        ≤ B^parentBudget ∧
      2+Tiny.makePrice z k + (3+childFee v k z t+z*z+z*z) ≤ B^leafBudget := by
  power_setup b.toBase
  have := size.vertices.down num
  have := r.region.down q.order
  have := creation b.toBase S size r
  have := toward b.toBase r
  constructor
  · change Power B _ parentBudget
    unfold Injection.fee
    closed_cost
  change Power B _ leafBudget
  unfold childFee entriesFee pairFee Tiny.makePrice Tiny.tableCost
  have := r.region
  have := capacity b.toBase r
  unfold Seeded.cost Seeded.fee
  closed_cost

variable {d : Nat} {root : Patch G} (sep : Power B L 20) (e : LastStep root g B L h k d)
    (no : root.p.holes = 0) (num : N ≤ n) (a : Tiny.World o.original (Tiny.pack o (children g) k).out)
    (faith : o.Exact) (metric : Realizes o.original δ) (grade : Graded o M ht)

include b size cap sep e no num a faith metric grade

theorem group_spec {w : Group G} (m : w ∈ g) :
    let u := group S I op w
    Complete δ u.out (together (Tiny.pack o w.children k).out) ∧
      expense u ≤ B^parentBudget + B^leafBudget*w.children.length := by
  have pad : h+h < 2^k := by
    apply b.fits (i:=2*E) _ (by decide)
    power_setup b.toBase
    have := size.darts
    closed_cost
  let q := Compact.make S o w.parent op
  let y := Tiny.pack o w.children k
  have small (x) (t : x ∈ w.children) : x.p.h ≤ B^tiny ∧ x.p.marks+1 ≤ portCap B L :=
    ⟨((e.refine w m).target _ t).1.1,Nat.add_le_add_right
      ((e.refine w m).target _ t).1.2 1⟩
  have sub : w.children ⊆ children g := fun _ p => List.mem_flatMap.mpr ⟨_,m,p⟩
  have cover := Tiny.leaf_cover S pad grade small (e.refine _ m).members sub
  have room := b.compact size (dart_bound w.parent S.darts)
  obtain ⟨u,c⟩ := table_spec S q.out I a metric faith room cap cover
  have r : q.work ≤ Compact.fee w.parent n h f k (n+h+f+1) :=
    Compact.bill S op (Nat.le_refl _)
  have x : y.work ≤ 1+(2+Tiny.makePrice (B^tiny) k)*w.children.length :=
    Tiny.pack_cost S pad (fun i h => (small _ h).1)
  have len : (Tiny.pack o w.children k).out.length = w.children.length := Wide.size ..
  obtain ⟨p₀,p₁⟩ := costs b S size q.out num (port_bound b.toBase sep)
    (Power.exactPow (a:=tiny)) (e.parent b sep no m)
  have v := Nat.mul_le_mul_right w.children.length p₁
  rw [Nat.add_mul] at v
  rw [len] at c
  refine ⟨u,?_⟩
  change expense ((table q.out I y.out).add (q.work+y.work+5)) ≤ _
  rw [expense_add]
  dsimp only [y] at *
  omega

def neighbors (H : Graph X) (x y : X) := ∃ c, H x y c

theorem level_spec (kept : ∀ i, root.kept i) (all : Family root (children g)) :
    let u := Wide.gather g (group S I op)
    Complete δ u.out (neighbors o.original) ∧ Power B (expense u) lastBudget := by
  have q := fun w m => group_spec b S size I cap op sep e no num a faith metric grade (w:=w) m
  refine ⟨union (p:=fun w => together (Tiny.pack o w.children k).out)
    (fun w h => (q w h).1) ?_,?_⟩
  · rintro x y ⟨c,i,h,_,l,r,d⟩
    obtain ⟨u,m,t⟩ := all.darts _ (kept i)
    obtain ⟨w,p,z⟩ := List.mem_flatMap.mp m
    have j := Tiny.includeArc o u (x:=x) (y:=y) (c:=c) ⟨i,h,t,l,r,d⟩
    obtain ⟨f,g⟩ := Tiny.inside o u x y c j
    exact ⟨_,p,_,Tiny.member.mpr ⟨_,z,rfl⟩,(Tiny.members ..).mpr f,(Tiny.members ..).mpr g⟩
  have c := Wide.gatherBound (u:=fun w => w.children.length) (fun w h => (q w h).2)
  rw [←parent_len,←children_len] at c
  apply Power.down _ c
  obtain ⟨u,l⟩ := e.counts b size sep
  power_setup b.toBase
  unfold gatherFee
  closed_cost

end Diameter.Near
