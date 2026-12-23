module

public import Diameter.Machine.HigherPasses
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! Layer tables, cofacial threshold scans and contraction. -/
realize_program_with Cluster.prep by
  intro D F i P n l r xs spans
  have e := List.length_filter_le (fun x => decide (TimeLine.fixed l r x)) spans
  simp [Meter.add]
  omega
realize_program_with Probe.one by pay_pass
realize_rec Probe.stack by
  intro V D F face n h m i A I J w L P W k x U
  pay_cases x
realize_rec Cluster.prepare by
  intro D F i P n x l r xs ys U
  have e : ys.length ≤ (Cluster.prep P n l r xs ys).work := by
    unfold Cluster.prep
    simp [Meter.add]
    omega
  pay_cases x

realize_program Diameter.Opening.Panel.build
realize_program Diameter.Opening.Packet.make
realize_program Diameter.Opening.Gallery.build
realize_program Diameter.RowPlan.solve
realize_program Diameter.Envelope.Plan.cache
realize_program Diameter.Envelope.Plan.compile
realize_program Diameter.Cuts.Frame.Inputs.implement
realize_program Diameter.Cuts.Frame.Scene.mount

/-! These arrays contain tables with executable projections.
The following definitions use the underlying maps directly so that
each stored function retains its execution bound. -/

namespace Diameter.Opening.Packet
open Planar.Credit
variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat}

def packed (S : G.Sphere face n h f) (r : Gallery u face n) (o : Origin G)
    (op : space n h f k) :=
  let xs := (holes u).attach
  (Meter.mk (xs.map (fun x => (make S r o op x).out))
    (1 + total (fun x => 2 + (make S r o op x).work) xs)).add (4*u.p.f+4)

theorem packed_all (S : G.Sphere face n h f) (r : Gallery u face n) (o : Origin G)
    (op : space n h f k) : packed S r o op = all S r o op := rfl

realize_program_with packed by
  intro X Y F G u face n h f k S r o op
  have b (xs : List {x // x ∈ holes u}) :
      mapFee xs (fun x => (make S r o op x).work) ≤
        total (fun x => 2+(make S r o op x).work) xs := by
    induction xs <;> simp [mapFee,total] at * <;> omega
  have e := b (holes u).attach
  simp [Meter.add,Index.length]
  omega
realize_as all by packed using packed_all
end Diameter.Opening.Packet

namespace Diameter.Tiny
variable {X Y : Type} {A : Layout X Y}

def packed (o : Origin A) [DecidableEq o.Point] (xs : List (Patch A)) (k : Nat) :=
  Meter.mk (xs.map (fun u => (make o u k).out)) (1+sumOf (fun u => 2+(make o u k).work) xs)

theorem packed_pack (o : Origin A) [DecidableEq o.Point] (xs : List (Patch A)) (k : Nat) :
    packed o xs k = pack o xs k := rfl

realize_program_with packed by
  intro X Y A o i xs k
  induction xs <;> simp [mapFee] at * <;> omega
realize_as pack by packed using packed_pack
end Diameter.Tiny

namespace Diameter.Layers
open Planar.Credit

variable {V D : Type} {n h m : Nat} [DecidableEq D] [Inhabited V] [Inhabited D]

def indexed (A : Layout V D) (I : Index V n) (J : Index D h) (scene : Nat → D → Int)
    (first : D) (sites : Fin m → D) (r k : Nat) : Meter (Data V D) :=
  let xs := List.range r
  let ys := xs.map (fun j => Cofacial.build A I J (scene j) first sites k)
  ⟨(ys.map Meter.out).toArray,1 + 3*xs.length +
    total (fun j => (Cofacial.build A I J (scene j) first sites k).work) xs⟩

theorem index_agree (A : Layout V D) (I : Index V n) (J : Index D h) (scene : Nat → D → Int)
    (first : D) (sites : Fin m → D) (r k : Nat) :
    indexed A I J scene first sites r k = index A I J scene first sites r k := rfl

realize_program_with indexed by
  intro V D n h m dec i j A I J s d f r k
  have b (xs : List Nat) : mapFee xs (fun i => (Cofacial.build A I J (s i) d f k).work) ≤
      3*xs.length+total (fun i => (Cofacial.build A I J (s i) d f k).work) xs := by
    induction xs <;> simp [mapFee,total] at * <;> omega
  have e := b (List.range r)
  simp at e ⊢
  omega
realize_as index by indexed using index_agree
end Diameter.Layers

namespace Diameter.Sort

variable {X : Type} (p : Compare X)

theorem merges (xs ys : List X) :
    (merge p xs ys).out.length = xs.length + ys.length := by
  fun_induction merge p xs ys <;> simp_all +zetaDelta <;> omega

theorem sorts (n : Nat) (xs : List X) :
    (sort p n xs).out.length = xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] | [_] => rfl
    | x::y::zs => simp only [sort,Meter.add_out,merges,ih,List.length_take,List.length_drop]; omega

theorem outputs (xs : List X) : (order p xs).out.length = xs.length :=
  sorts p _ _

end Diameter.Sort

realize_program_with Cuts.Frame.Scene.deploy by
  intros
  simp [Index.length,Sort.outputs,Cuts.Frame.Scene.mount,Meter.add]
  omega
