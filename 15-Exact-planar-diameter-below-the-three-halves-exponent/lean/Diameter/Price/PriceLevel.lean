module

public import Diameter.Price.DivisionBill

@[expose] public section

/-!
# Charging all subcalls on a level
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

open Analysis

variable {B h t l N m r i j : Nat}

open Carve

def finish (I : Index X n) (t m : Nat) (zs : List (Zone X)) :=
  if m = 0 then ordinary I zs t else rapid I zs t m

def merge (I : Index X n) (k : Nat) (w : Y → Int) (f : Patch G → Meter Table)
    (r m : Nat) (u : Patch G) :=
  let d := pieces k r u
  let z := bundle I k w f d.out
  (finish I (limits k r) m z.out).add (d.work+z.work+6)

def Fits (B i j m : Nat) :=
  (m = 0 ∧ 2*j ≤ 31+i) ∨ (m = B^(6*K) ∧ i = 28 ∧ j = 32)

structure Good (I : Index X n) (w : Y → Int) (B i : Nat)
    (f : Patch G → Meter Table) (u : Patch G) : Prop where
  correct : Feasible (graph u w) (price I (f u).out)
  fast : Power B (f u).work (request i)

def Works (I : Index X n) (w : Y → Int) (B i : Nat) (f : Patch G → Meter Table) :=
  ∀ u, Safe (graph u w) → Size B i u → Good I w B i f u

variable {f : Patch G → Meter Table} {xs : List (Patch G)}
  (b : Space B k) (cap : n ≤ 2^k)

include b cap in
theorem bottom_works (I : Index X n) (w : Y → Int) :
    Works (G:=G) I w B 12 (bottom I w) := by
  intro u s z
  obtain ⟨a,t⟩ := bottom_spec I cap s
  exact ⟨a,(bottom_bill b.toBase z).down t⟩

include b in
theorem priced_work (a : Size B i u) (lo : 12 ≤ i) (hi : i ≤ 28)
    (current : Power B (f u).work (request i))
    (cost : (data I k w u (f u).out).work ≤ dataFee k u.p.n u.p.h (u.p.marks+1) u.p.holes) :
    Power B (priced I k w f u).work (request i+10) := by
  have base := b.toBase
  power_setup base
  have d := (child_bill base a hi).down cost
  unfold priced
  rw [next_work]
  unfold request at *
  unfold K at *
  rank_cost

include b in
theorem bundle_bill (d : Partitions k (scope B i) u xs) (a : Size B j u)
    (lt : i < j) (per : ∀ v ∈ xs, Power B (priced I k w f v).work (request i+10)) :
    Power B (bundle I k w f xs).work (request j-100) := by
  have base := b.toBase
  power_setup base
  have many := amount b a lt d
  refine Power.down ?_ (Wide.cost (fun x e => (per x e).out))
  unfold patches at many
  unfold request K at *
  rank_cost

include b in
theorem level_bill {c z p : Nat} (lo : 12 ≤ j)
    (x : Power B c (2*(j*K)+4000)) (y : Power B z (request j-100))
    (q : Power B p (2*(j*K)+31*K+50000)) :
    Power B (c+z+6+p) (request j) := by
  have base := b.toBase
  power_setup base
  unfold request K at *
  rank_cost

include b cap in
theorem finish_spec {zs : List (Zone X)} (safe : Safe (graph u w))
    (q : World I (graph u w) zs)
    (ok : ∀ z ∈ zs, Zone.Ordered I z)
    (sz : ∀ z ∈ zs, Zone.Small z (scope B i) (limits k (scope B i)) l)
    (holes : Power B l 5000)
    (lo : 12 ≤ i) (lt : i < j) (many : Power B zs.length (patches i j))
    (type : Fits B i j m) :
    let p := finish I (limits k (scope B i)) m zs
    Feasible (graph u w) (price I p.out) ∧ Power B p.work (2*(j*K)+31*K+50000) := by
  have power : Power B (scope B i) (2*(i*K)) := Power.exactPow
  have limit := limit_power b.toBase i
  rcases type with ⟨rfl,z⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨v,d⟩ := ordinary_spec cap q safe sz
    have t := (plain_bill b.toBase lo lt z power limit many).down d
    exact ⟨v,t.lift b.two (Nat.add_le_add_left (by decide) _)⟩
  have pos : 0 < B^(6*K) := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) b.two)
  obtain ⟨v,d⟩ := rapid_spec cap pos q safe sz ok
  rw [finish,ite_eq_right (Nat.ne_of_gt pos)]
  exact ⟨v,((top_bill b.toBase power limit many holes).down d).lift b.two (by decide)⟩

theorem dart_room {a d t : Nat} (q : 7*d+2 < t) (p : a ≤ d) : a+d < t := by omega

include b cap in
theorem after_division (prev : Works I w B i f) (lo : 12 ≤ i) (hi : i ≤ 28) (lt : i < j)
    (type : Fits B i j m) (safe : Safe (graph u w)) (a : Size B j u)
    (d : Meter (List (Patch G))) (part : Partitions k (scope B i) u d.out)
    (c : Power B d.work (2*(j*K)+4000)) :
    let z := bundle I k w f d.out
    let q := (finish I (limits k (scope B i)) m z.out).add (d.work+z.work+6)
    Feasible (graph u w) (price I q.out) ∧ Power B q.work (request j) := by
  let z := bundle I k w f d.out
  have h : 12 ≤ j := Nat.le_trans lo (Nat.le_of_lt lt)
  have enough (v) (e : v ∈ d.out) : v.p.n+v.p.h < 2^k := by
    have p := Price.fits b (child_size b a lt part e)
    exact dart_room p v.p.vertices
  have vgood (v) (e : v ∈ d.out) := prev v (subsafe (part.members.nested _ e) safe)
    (child_size b a lt part e)
  have wf := world part.members cap enough (f:=f) (w:=w) (I:=I)
    (fun v e => (vgood v e).correct)
  have ord (y) (e : y ∈ z.out) : Zone.Ordered I y := by
    obtain ⟨v,g,rfl⟩ := Wide.mem.mp e
    exact ordered (vgood _ g).correct cap (enough _ g)
  have sz (y) (e : y ∈ z.out) :
      Zone.Small y (scope B i) (limits k (scope B i)) (u.p.holes+height k+1) := by
    obtain ⟨v,g,rfl⟩ := Wide.mem.mp e
    obtain ⟨⟨t,p⟩,_,l⟩ := part.target _ g
    exact small I k w _ t (Nat.add_le_add_right p _) (Nat.add_le_add_right l _)
  have nchild : Power B z.out.length (patches i j) := by
    unfold z bundle
    rw [Wide.size]
    exact amount b a lt part
  obtain ⟨ok,p⟩ := finish_spec b cap safe wf ord sz (l_bound b a) lo lt nchild type
  have charge (v) (e : v ∈ d.out) :
      Power B (priced I k w f v).work (request i+10) :=
    priced_work b (child_size b a lt part e) lo hi (vgood v e).fast
      (data_cost (vgood v e).correct cap (enough v e))
  exact ⟨ok,level_bill b h c (bundle_bill b part a lt charge) p⟩

include b cap in
theorem merge_works (prev : Works I w B i f) (lo : 12 ≤ i) (hi : i ≤ 28) (lt : i < j)
    (type : Fits B i j m) : Works I w B j (merge I k w f (scope B i) m) := by
  intro u safe a
  have h := divide_bill b a lo lt
  have e := after_division b cap prev lo hi lt type safe a _ h.1 h.2
  exact ⟨e.1,e.2⟩

def stage20 (I : Index X n) (k B : Nat) (w : Y → Int) (u : Patch G) :=
  merge I k w (bottom I w) (B^(2*(12*K))) 0 u

def stage25 (I : Index X n) (k B : Nat) (w : Y → Int) (u : Patch G) :=
  merge I k w (stage20 I k B w) (B^(2*(20*K))) 0 u

def stage28 (I : Index X n) (k B : Nat) (w : Y → Int) (u : Patch G) :=
  merge I k w (stage25 I k B w) (B^(2*(25*K))) 0 u

def stage32 (I : Index X n) (k B : Nat) (w : Y → Int) (u : Patch G) :=
  merge I k w (stage28 I k B w) (B^(2*(28*K))) (B^(6*K)) u

include b cap

theorem at20 (I : Index X n) (w : Y → Int) :
    Works (G:=G) I w B 20 (stage20 I k B w) :=
  merge_works b cap (bottom_works b cap I w) (by decide) (by decide)
    (j:=20) (by decide) (.inl ⟨rfl,by decide⟩)

theorem at25 (I : Index X n) (w : Y → Int) :
    Works (G:=G) I w B 25 (stage25 I k B w) :=
  merge_works b cap (at20 b cap I w) (by decide) (by decide)
    (j:=25) (by decide) (.inl ⟨rfl,by decide⟩)

theorem at28 (I : Index X n) (w : Y → Int) :
    Works (G:=G) I w B 28 (stage28 I k B w) :=
  merge_works b cap (at25 b cap I w) (by decide) (by decide)
    (j:=28) (by decide) (.inl ⟨rfl,by decide⟩)

theorem at32 (I : Index X n) (w : Y → Int) :
    Works (G:=G) I w B 32 (stage32 I k B w) :=
  merge_works b cap (at28 b cap I w) (by decide) (by decide)
    (j:=32) (m:=B^(6*K)) (by decide) (.inr ⟨rfl,rfl,rfl⟩)

end Diameter.Price
