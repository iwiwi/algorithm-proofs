module

public import Diameter.Price.Zone

@[expose] public section

/-!
# Reconciling prices across a family of patches

No uniqueness of the name of a port is assumed. Every occurrence
is priced at the very same minimum after boundary relaxation.
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

variable {zs : List (Zone X)} {a : Zone X} {s : Table} {r t l m b : Nat}

def cliques (I : Index X n) (zs : List (Zone X)) := combine zs (Zone.edge I)

structure World (I : Index X n) (H : Graph X) (zs : List (Zone X)) : Prop where
  valid : ∀ a ∈ zs, Zone.Valid I H a
  agreement : ∀ a ∈ zs, ∀ b ∈ zs, ∀ x ∈ a.points, x ∈ b.points →
    a = b ∨ x ∈ a.ports ∧ x ∈ b.ports
  edges : ∀ x y c, H x y c → ∃ a ∈ zs, x ∈ a.points ∧ y ∈ a.points ∧
    ∀ v ∈ a.ports, Zone.dist I a x v ≤ c + Zone.dist I a y v

def reserve (zs : List (Zone X)) := zs.flatMap Zone.ports

def liftPrices (I : Index X n) (zs : List (Zone X)) (s : Table) :=
  let ys := gatherAll zs (Zone.write I s)
  (putAll I ys.out).add (ys.work+4)

def liftFee (k r t N : Nat) :=
  let u := gatherFee (Zone.writeFee k r t) N
  u+4+putFee k u

theorem covered (I : Index X n) (zs : List (Zone X)) : Covers (cliques I zs) (reserve zs) := by
  rintro x y c ⟨a,m,p,q,_⟩
  exact ⟨List.mem_flatMap.mpr ⟨_,m,p⟩,List.mem_flatMap.mpr ⟨_,m,q⟩⟩

theorem reserved (small : ∀ a ∈ zs, Zone.Small a r t l) :
    (reserve zs).length ≤ t*zs.length := by
  induction zs with
  | nil => simp [reserve]
  | cons a zs ih =>
    have p := (small _ (List.mem_cons_self ..)).ports
    have q := ih (fun a m => small a (List.mem_cons_of_mem _ m))
    unfold reserve at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

namespace World

variable (w : World I H zs)
include w

theorem validCost (safe : Safe H) : Safe (cliques I zs) := by
  have proj (x y c) (q : Walk (cliques I zs) x y c) : Walk H x y c := by
    induction q with
    | nil => exact .nil _
    | step e _ ih =>
      obtain ⟨a,m,h⟩ := e
      exact ((w.valid _ m).real h).append ih
  exact fun _ _ p => safe _ _ (proj _ _ _ p)

theorem part (q : Feasible (cliques I zs) (price I s)) (m : a ∈ zs)
    (p : x ∈ a.points) :
    price I (liftPrices I zs s).out x = Zone.extension I a s x := by
  have hit : ∃ c, (x,c) ∈ (gatherAll zs (Zone.write I s)).out :=
    ⟨_,(gatherAll_mem _).mpr ⟨a,m,(Zone.written I s).mpr ⟨p,rfl⟩⟩⟩
  obtain ⟨b,l,r⟩ := (gatherAll_mem _).mp (put_spec I hit)
  obtain ⟨v,c⟩ := (Zone.written I s).mp r
  refine Eq.trans c.symm ?_
  rcases w.agreement a m b l x p v with rfl|⟨u,h⟩
  · rfl
  have localPrice (d : Zone X) (e : d ∈ zs) : Feasible (Zone.edge I d) (price I s) :=
    fun x y c i => q x y c ⟨d,e,i⟩
  rw [Zone.stands (w.valid a m) (localPrice a m) u,Zone.stands (w.valid b l) (localPrice b l) h]

theorem extendsPrices (q : Feasible (cliques I zs) (price I s)) :
    Feasible H (price I (liftPrices I zs s).out) := by
  intro x y c e
  obtain ⟨a,m,r,t,h⟩ := w.edges _ _ _ e
  rw [w.part q m r,w.part q m t]
  have ne := (w.valid _ m).nonempty
  have : Zone.extension I a s x - c ≤ Zone.extension I a s y := by
    apply (Zone.extension_spec ne ..).mpr
    intro v p
    have := Zone.extension_le ne I s x p
    have := h v p
    omega
  omega

theorem lift_cost (cap : n ≤ 2^k) (small : ∀ a ∈ zs, Zone.Small a r t l) (s : Table) :
    (liftPrices I zs s).work ≤ liftFee k r t zs.length := by
  let u := gatherFee (Zone.writeFee k r t) zs.length
  let y := gatherAll zs (Zone.write I s)
  have m : volume y ≤ u :=
    gather (fun a h => Zone.write_cost I cap s (w.valid _ h).nonempty (small _ h))
  unfold volume at m
  have w' := put_work cap I y.out
  have g : putFee k y.out.length ≤ putFee k u :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  exact Nat.add_le_add (Nat.add_le_add_right (by omega : y.work ≤ u) _) (Nat.le_trans w' g)

end World

def settle (I : Index X n) (zs : List (Zone X)) (f : Action X) (b : Nat) :=
  let p := loop I f b
  (liftPrices I zs p.out).add (p.work+3)

theorem settle_spec (cap : n ≤ 2^k) (w : World I H zs) (safe : Safe H)
    (small : ∀ a ∈ zs, Zone.Small a r t l) (enough : t*zs.length ≤ b)
    {g : Action X} (good : OffersFor I (cliques I zs) g) (cost : ∀ s, volume (g s) ≤ m) :
    let u := settle I zs g b
    Feasible H (price I u.out) ∧
      u.work ≤ loopFee k b m+3+liftFee k r t zs.length :=
  ⟨w.extendsPrices (correct good (w.validCost safe) (covered I zs)
      (Nat.le_succ_of_le (Nat.le_trans (reserved small) enough))),
    Nat.add_le_add (Nat.add_le_add_right (charged cap I g b cost) _) (w.lift_cost cap small _)⟩

end Diameter.Price
