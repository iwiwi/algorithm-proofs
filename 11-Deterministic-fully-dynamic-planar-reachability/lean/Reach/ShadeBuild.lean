module
public import Reach.SignWiring

@[expose] public section

/-! Production of the four signed ranges at each participating source. Queries into the sweep tables do not rerun the sweeps. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {v w : I → List Nat} {A B : I → Wave.Arcs}
  {p x y z a b n m : I → Nat} {Q : I → Tree Nat} {D : I → PairTable}
  {s t : I → Option Nat} {u : I → Bool}
variable {pos : I → Nat → Nat} {F G : I → Column}
  {d e : I → Hit} {r q : I → Option Hit} {o : I → Choice}
variable {c : I → Frame Nat} {E : I → Net Nat} {T : I → PredV Nat}

def fields (c : Frame Nat) (l : List Arc) :=
  (boxData l (c.port false) (c.len false),boxData l (c.port true) (c.len true))

theorem make_fields (q : Quick Γ l) (h : Nav Γ c) :
    Makes Γ (fun i => fields (c i) (l i)) (fun i => budget (c i) (l i)) :=
  ((make_boxes q (pos:=fun i => (c i).port false) (h.visit false) (h.size false)).relax
    (b:=fun i => budget (c i) (l i)) (fun _ => Nat.add_le_add_left (each_part ..) _)).pair
    ((make_boxes q (pos:=fun i => (c i).port true) (h.visit true) (h.size true)).relax
    (fun _ => Nat.add_le_add_left (each_part ..) _))

theorem read_field (h : Nav Γ c) (q : Quick Γ (fun i => fields (c i) (l i)))
    (a : Quick Γ x) (u b : Bool) :
    Quick Γ (fun i => Code.field (c i) (l i) (x i) u b) := by
  cases u
  · exact fast_boxes (l:=l) (pos:=fun i => (c i).port false) q.first (h.size false) a b
  exact fast_boxes (l:=l) (pos:=fun i => (c i).port true) q.second (h.size true) a b

theorem read_rect {z : I → Nat × Nat} (h : Nav Γ c)
    (q : Quick Γ (fun i => fields (c i) (l i))) (a : Quick Γ z) :
    Quick Γ (fun i => rect (c i) (l i) (z i)) :=
  let k := read_field (l:=l) h q a.first
  a.first.pair (a.second.pair (((k false false).pair (k false true)).pair
    ((k true false).pair (k true true))))

theorem read_pin {z : I → Nat × Nat} (h : Nav Γ c) (a : Quick Γ z) :
    Quick Γ (fun i => pin (c i) (z i)) :=
  a.first.pair (a.second.pair ((h.side _ _ _ (Link.same _) a.first).pair (h.rank _ _ _ (Link.same _) a.first)))

theorem make_shade {W : I → Hub.Wiring} (h : Nav Γ c)
    (q : Quick Γ (fun i => fields (c i) (l i))) (r : Quick Γ W) (b : Bool) :
    Hub.Built Γ (fun i => shade (c i) (l i) (W i) b) (fun i => Hub.volume (W i)) := by
  let cost i := Hub.volume (W i)
  have a := r.first.map (m:=fun i => rect (c i) (l i))
    (fun _ π _ p _ z => read_rect (l:=fun j => l (π j)) (h.get p) (p.get q) z)
  have y := r.second.map (m:=fun i => pin (c i))
    (fun _ _ _ p _ z => read_pin (h.get p) z)
  have e : Soft Γ cost cost := Soft.point (fun _ => Nat.le_succ _)
  exact (Hub.Stored.pack (bitIndex b) (u:=Prod.fst) (v:=Prod.fst)
    (fun z => z.first) (fun z => z.first) (a.relax (b:=cost) (fun _ => Nat.le_add_right ..))
    (y.relax (fun _ => Nat.le_add_left ..))
    (Soft.point (by intro; simp [cost,Hub.volume]; omega))
    (Soft.point (by intro; simp [cost,Hub.volume]; omega)) e).run e

end Reach.Sweeps
