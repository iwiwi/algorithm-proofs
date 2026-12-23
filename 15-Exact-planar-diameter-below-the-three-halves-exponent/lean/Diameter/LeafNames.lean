module

public import Diameter.LeafExceptions

@[expose] public section

/-!
# One answer for every source in the parent
-/

namespace Diameter.Tiny.Data

open Names Meter Planar.QCircuit

variable {V U : Type} [Inhabited V] {G : Graph V} {xs : List (Data V)}
  {δ : V → V → Int} {t R z n k : Nat} {price : U → Nat → Int}

variable (d : Data V) (bonus : Reward V)
  (I : Index U n) (src : U → V) (back : V → U)

def issue (price : U → Nat → Int) : Meter (Records V) :=
  let e := plain (fun x i => ⟨price x i,12⟩) d.ports.length
  let s := Names.pack I e d.ports.length
  let a := d.answers s.out bonus I back src
  (Records.emit I src a.out).add (s.work+a.work+4)

def issueFee (n k z t R : Nat) :=
  fee n t (plainCost t 12) 12 (leafTypes t R) k +
    answerFee n k z t R+4+(n+1+(1+(2+(18+Labels.fee z+3))*n))

def needs (x y : V) := (∃ i, src i = x) ∧ y ∈ d.points

variable {d src back} (p : d.points ≠ []) (size : d.Size z t R)
  (left : ∀ x ∈ d.points, src (back x) = x)
  (right : ∀ x, back (src x) = x)

include p size left right in
theorem issue_spec (a : World G xs) (metric : Realizes G δ) (pict : PlanarImage δ)
    (m : d ∈ xs) (room : n < 2^k) (good : ∀ x i, i < d.ports.length →
      price x i = d.weight δ src x i) :
    let r := d.issue bonus I src back price
    Records.Valid (score δ bonus) r.out (d.needs src) ∧ r.work ≤ issueFee n k z t R ∧
    r.out.length = n := by
  obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil _ p
  have ne := (a.valid d m).nonempty x h
  have pos := List.length_pos_iff.mpr ne
  let get := fun x i => (⟨price x i,12⟩ : Meter Int)
  let s := Names.pack I (plain get d.ports.length) d.ports.length
  obtain ⟨yes,b,c⟩ := spec (plain_spec (f:=d.weight δ src) (r:=get)
    (fun x i l => ⟨good _ _ l,Nat.le_refl 12⟩) pos I size.ports)
    pos room (count a metric m pict size ne src)
  obtain ⟨answers,w,ca⟩ := answers_spec bonus I back p ne size left right yes
    a metric m (Nat.le_of_lt room) b
  let g := (d.answers s.out bonus I back src).out
  have test (x : U) (Z : Int) :
      Z ≤ (g x).out ↔ ∃ y, d.needs src (src x) y ∧ Z ≤ score δ bonus (src x) y := by
    refine (answers x Z).trans ?_
    exact exists_congr (fun _ => and_congr_left' (and_iff_right ⟨x,rfl⟩).symm)
  obtain ⟨valid,cost,len⟩ := Records.emit_spec I src g test (fun _ _ h => h.1) w
  have ec : fee n d.ports.length (plainCost t 12) 12 (leafTypes t R) k ≤
      fee n t (plainCost t 12) 12 (leafTypes t R) k := by
    have := size.ports
    unfold fee perRep
    extend_count
  exact ⟨valid,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans c ec) ca) _)
    cost,len⟩

end Diameter.Tiny.Data
