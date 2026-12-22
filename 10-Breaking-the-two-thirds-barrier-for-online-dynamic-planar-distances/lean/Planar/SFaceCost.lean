module
public import Planar.SRebase

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Credit QPiece
open scoped Classical

namespace Shore
variable (a : Shore)
def effort (P : a.Selection) := (a.h+1)*a.credit P
def fee := (a.h+1)*a.charge
def allowance := (a.h+1)*a.limit

theorem start_time (u : a.U) :
    a.bill u (fun _ => False) a.d.area ≤ a.z^11+(a.h+1)*(a.d.area*3+1) := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have w := a.ix.bound (a.need u (fun _ => False))
  have z := a.ix.bound (a.newRows u (fun _ => False))
  have := a.d.dimension
  unfold pace Deck.area
  omega

end Shore

namespace Rise
variable (r : Rise)

def regular := r.a.g+r.a.z^11*r.a.g+
    (r.a.h+1)*((r.a.d.C.len+r.width+r.a.d.C.len+1)*r.a.g)
def amount := r.a.g + total r.work (Index.fin r.a.g).list
def payment := r.regular + r.a.fee

theorem pace_eq :
    total (fun u => r.fresh.pace u (r.keep u) (r.budget u)+1) (Index.fin r.a.g).list =
      (r.a.d.C.len+r.width+r.a.d.C.len+1)*r.a.g + r.cost := by
  let D := (Index.fin r.a.g).list
  let f u := r.a.ix.count (r.drop u)
  let g u := r.a.ix.count (r.fresh.need u (r.keep u))
  let k u := r.a.ix.count (r.gain u)
  change total (fun u => r.a.d.C.len+f u+r.width+r.a.d.C.len+g u+k u+1) D =
    _ + (total f D + (total k D + total g D))
  have eq (I : Type) (L : List I) (a b : Nat) (f g k : I → Nat) :
      total (fun u => a+f u+b+a+g u+k u+1) L =
      (a+b+a+1)*L.length + (total f L + (total k L + total g L)) := by
    simp only [total_add,total_const,Nat.add_mul,Nat.one_mul]
    omega
  have m := eq _ D r.a.d.C.len r.width f g k
  unfold D at m
  rw [Index.length] at m
  exact m

theorem split :
    r.amount = r.regular + (r.a.h+1)*r.cost := by
  change r.a.g + total (fun u => r.a.z^11 +
    (r.a.h+1)*(r.fresh.pace u (r.keep u) (r.budget u)+1)) (Index.fin r.a.g).list = _
  erw [total_add,total_const,Index.length,total_scale,r.pace_eq,Nat.mul_add]
  unfold regular;omega

theorem amortized :
    r.amount + r.fresh.effort r.next ≤ r.payment + r.a.effort r.P := by
  have t := Nat.mul_le_mul_left (r.a.h+1)
    (r.a.amortized r.e r.v r.legal r.P r.up r.ok)
  change _*(r.cost + r.fresh.credit r.next) ≤ _*(r.a.charge+r.a.credit r.P) at t
  rw [Nat.mul_add,Nat.mul_add] at t
  rw [r.split]
  change _ + (r.a.h+1)*r.fresh.credit r.next ≤
    r.regular + (r.a.h+1)*r.a.charge + (r.a.h+1)*r.a.credit r.P
  omega

theorem peak :
    r.amount ≤ r.regular + 3*r.a.allowance := by
  rw [r.split]
  apply Nat.add_le_add_left
  refine Nat.le_trans (Nat.mul_le_mul_left _ (r.a.cap r.e r.v r.legal r.P)) ?_
  rw [Nat.mul_left_comm];exact Nat.le_refl _

end Rise

namespace Ctx
variable {I : Type} {G : Ctx I} {a : I → Shore} {r : I → Rise} {u : ∀ i, (a i).U}
  {z x y : I → Nat} {k : Nat}

theorem Bound.const_mul (q : G.Bound x y) (m : Nat) :
    G.Bound (fun i => m*x i) y := by
  exact (Bound.product (Small.const G m) (fun i => Nat.mul_le_mul_left _ (Nat.le_succ (x i)))).trans q

theorem Bound.mul_const (q : G.Bound x y) (m : Nat) :
    G.Bound (fun i => x i*m) y := (q.const_mul m).shrink (fun _ => Nat.le_of_eq (Nat.mul_comm ..))

theorem Coast.hplus (b : G.Coast a) :
    G.Bound (fun i => (a i).h+1) (fun i => (a i).z^6) := b.unit.inc 6

theorem Coast.charge (b : G.Coast a) :
    G.Bound (fun i => (a i).charge) (fun i => (a i).z^9) :=
  (((b.count.const_mul 5).add (b.unit.mul (Bound.self _ (fun i => (a i).z^7))
    b.groups)).const_mul 3).add b.count

theorem Coast.fee (b : G.Coast a) :
    G.Bound (fun i => (a i).fee) (fun i => (a i).z^15) :=
  b.unit.mul b.hplus b.charge

theorem Coast.allowance (b : G.Coast a) :
    G.Bound (fun i => (a i).allowance) (fun i => (a i).z^17) :=
  b.unit.mul b.hplus (b.unit.mul b.count b.groups)

theorem Coast.effort (b : G.Coast a) (P : ∀ i, (a i).Selection) :
    G.Bound (fun i => (a i).effort (P i)) (fun i => (a i).z^17) :=
  b.unit.mul b.hplus (((b.unit.mul b.count b.groups).const_mul 2).shrink
    (fun i => (a i).reserve (P i)))

theorem Rising.regular (b : G.Rising r)
    (c : G.Bound (fun i => (r i).a.d.C.len) (fun i => (r i).a.z^2))
    (m : G.Bound (fun i => (r i).width) (fun i => (r i).a.z^7)) :
    G.Bound (fun i => (r i).regular) (fun i => (r i).a.z^15) :=
  let u := b.data.area
  let v := c.more (u.unit.le 2 7 (by decide))
  ((u.groups.more (u.unit.le _ 15 (by decide))).add
    ((u.unit.mul (Bound.self _ (fun i => (r i).a.z^11)) u.groups).more
      (u.unit.le _ _ (by decide)))).add
    (u.unit.mul u.hplus (u.unit.mul (u.unit.plusOne ((v.add m).add v)) u.groups))

end Ctx
end Planar.SCPU
