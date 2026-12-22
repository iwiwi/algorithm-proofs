module
public import Planar.SFace

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout Credit QPiece
open scoped Classical

structure District where
  d : Deck
  z : Nat
  pos : 0 < z

namespace District
variable (a : District)
abbrev V := a.d.V
abbrev D := a.d.b.p.D
abbrev F := {j // j ∈ a.d.b.a.holes}

def faces : Dict a.F :=
  ⟨fun j => a.d.b.a.f j.val,fun _ _ h => Subtype.ext (a.d.b.a.face _ _ h),
   a.d.b.a.holes.attach,fun _ => List.mem_attach ..,by
      apply Dict.distinct_map (f:=fun x => id x.val)
      rw [List.attach_map_val,List.map_id];exact a.d.b.a.distinct⟩

theorem faces_seq :
    seq (fun x => nat (a.faces.key x)) a.faces.xs =
    seq (fun x => nat (a.d.b.a.f x)) a.d.b.a.holes := by
  rw [←seq_map nat a.faces.key,←seq_map nat a.d.b.a.f]
  exact congrArg (seq nat) List.attach_map_val

def shore (j : a.F) : Shore := ⟨a.d,a.z,a.pos,j.val,j.property⟩
abbrev Selection := ∀ j : a.F, (a.shore j).Selection
def Capped (p : a.Selection) := ∀ j : a.F, (a.shore j).Capped (p j)
def start : a.Selection := fun j => (a.shore j).start
def wallet (p : a.Selection) := total (fun j => (a.shore j).effort (p j)) a.faces.xs
def records (p : a.Selection) := a.faces.record (fun j => (a.shore j).state (p j))
def core := pair a.d.bundle a.d.layout
def store (p : a.Selection) := pair a.core (a.records p)

theorem capped : a.Capped a.start := fun j => (a.shore j).capped _

theorem rim (j : a.F) : (a.shore j).m ≤ a.d.b.p.marks :=
  a.d.b.p.G.darts.count_le (fun e h => show a.d.b.p.region.hole (a.d.b.p.face e) by
    change a.d.b.p.face e = j.val at h
    rw [h];exact (a.d.b.a.mem _).mp j.property)

theorem scale (j : a.F) : a.z^6 * (a.shore j).g ≤ a.d.b.p.marks + a.z^6 := by
  apply Nat.le_trans _ (Nat.add_le_add_right (a.rim j) (a.z^6))
  change (a.shore j).h * Blocks.number (a.shore j).m (a.shore j).h ≤ (a.shore j).m + (a.shore j).h
  rw [Blocks.number,Nat.mul_comm]
  exact Nat.le_trans (Nat.div_mul_le_self ..) (Nat.sub_le ..)

end District

structure Migration where
  a : District
  p : a.Selection
  ok : a.Capped p
  e : a.D
  v : Nat
  legal : v ≤ a.d.fee
  up : a.d.b.w e ≤ v

namespace Migration
variable (r : Migration)
def rise (j : r.a.F) : Rise := ⟨r.a.shore j,r.p j,r.ok j,r.e,r.v,r.legal,r.up⟩
def fresh : District := ⟨r.a.d.revised r.e r.v r.legal,r.a.z,r.a.pos⟩
def next : r.fresh.Selection := fun j => (r.rise j).next
theorem ok' : r.fresh.Capped r.next := fun j => (r.rise j).ok'

abbrev owner := r.a.d.C.host r.e
abbrev width := (r.a.d.a r.owner).marks.length
def price (j : r.a.F) := r.a.z^11 + (r.rise j).amount
def pay (j : r.a.F) := r.a.z^11 + (r.rise j).payment
def cost := r.a.faces.size + total r.price r.a.faces.xs
def bill := r.a.faces.size + total r.pay r.a.faces.xs

theorem amortized :
    r.cost + r.fresh.wallet r.next ≤ r.bill + r.a.wallet r.p := by
  let x := fun j => (r.rise j).fresh.effort (r.rise j).next
  let y := fun j => (r.a.shore j).effort (r.p j)
  have t := total_le r.a.faces.xs (fun j => r.price j + x j)
    (fun j => r.pay j + y j) (fun j _ => by
      simp only [price,pay,Nat.add_assoc]
      exact Nat.add_le_add_left (r.rise j).amortized _)
  rw [total_add,total_add] at t
  unfold cost bill
  rw [Nat.add_assoc,Nat.add_assoc]
  exact Nat.add_le_add_left t _

end Migration

end Planar.SCPU
