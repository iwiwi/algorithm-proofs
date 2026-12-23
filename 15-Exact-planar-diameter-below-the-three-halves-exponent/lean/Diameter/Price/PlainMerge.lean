module

public import Diameter.Price.Glue

@[expose] public section

/-!
# Explicit relaxation for intermediate divisions
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

variable {zs : List (Zone X)} {a : Zone X} {s : Table} {r t l b : Nat}

def propose (I : Index X n) (a : Zone X) (s : Table) (x y : X) : Meter (X × Int) :=
  let g := Zone.offer I a s x y
  ⟨(x,g.out),g.work+2⟩

def pairs (I : Index X n) (a : Zone X) (s : Table) : Meter (Offers X) :=
  gatherAll a.ports fun x => batch a.ports (propose I a s x)

def pairFee (k t : Nat) :=
  1+(3+(1+(2+(Zone.bidFee k+2))*t)+t)*t+t*t

theorem pairs_spec (I : Index X n) (a : Zone X) : OffersFor I (Zone.edge I a) (pairs I a) := by
  intro p x z
  constructor
  · rintro ⟨c,m,l⟩
    rw [pairs,gatherAll_mem] at m
    obtain ⟨v,h,q⟩ := m
    obtain ⟨y,j,e⟩ := (batch_mem _).mp q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,_,⟨h,j,rfl⟩,l⟩
  rintro ⟨y,c,⟨h,j,rfl⟩,l⟩
  exact ⟨_,(gatherAll_mem _).mpr ⟨_,h,(batch_mem _).mpr ⟨_,j,rfl⟩⟩,l⟩

theorem pairs_cost (I : Index X n) (cap : n ≤ 2^k) (s : Table)
    (small : a.ports.length ≤ t) : volume (pairs I a s) ≤ pairFee k t := by
  have w (x) : (batch a.ports (propose I a s x)).work ≤ 1+(2+(Zone.bidFee k+2))*t :=
    Nat.le_trans (batch_cost (f:=propose I a s x)
      (fun y _ => Nat.add_le_add_right (Zone.bid_cost I cap a s x y) 2))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
  obtain ⟨c,h⟩ := gatherAll_cost (xs:=a.ports) (fun x _ => w x)
    (fun x _ => by rw [batch_length];exact small)
  exact Nat.add_le_add (Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _))
    (Nat.le_trans h (Nat.mul_le_mul_left _ small))

def ordinary (I : Index X n) (zs : List (Zone X)) (t : Nat) :=
  (settle I zs (together zs (pairs I)) (t*zs.length)).add 3

def ordinaryFee (k r t N : Nat) :=
  3+(loopFee k (t*N) (gatherFee (pairFee k t) N)+3+liftFee k r t N)

theorem ordinary_spec (cap : n ≤ 2^k) (w : World I H zs) (safe : Safe H)
    (small : ∀ a ∈ zs, Zone.Small a r t l) :
    let q := ordinary I zs t
    Feasible H (price I q.out) ∧ q.work ≤ ordinaryFee k r t zs.length := by
  have c (s) : volume (together zs (pairs I) s) ≤ gatherFee (pairFee k t) zs.length :=
    gather (fun a m => pairs_cost I cap s (small a m).ports)
  obtain ⟨a,b⟩ := settle_spec cap w safe small (Nat.le_refl _)
    (combined (fun a _ => pairs_spec I a)) c
  exact ⟨a,Nat.add_le_add_left b _⟩

end Diameter.Price
