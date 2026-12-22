module
public import Reach.WheelGroups

@[expose] public section

/-! One pass over the static rotations. Temporary storage and work for each group are charged against the length of that group. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
open Wagner Model
variable {G : Rel Nat} {A : Wave.Arcs} {T : Tree DF.Call}

open Process
noncomputable section
variable {g : Source} {q : DF.Atlas} {H : Wave.Arcs}

variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {Q : I → DF.Atlas} {T : I → Tree DF.Call} {H : I → Wave.Arcs}
  {r : I → Nat} {a : I → DF.Call}

def job (q : DF.Atlas) (R : Nat) (_ : Nat) (A : Wave.Arcs) :=
  start (needles q.2 A) R

def batches (q : DF.Atlas) (H : Wave.Arcs) (R : Nat) := batch (lines q H) (job q R)

theorem line_length (q : DF.Atlas) (H : Wave.Arcs) :
    (lines q H).length ≤ H.length := by
  rw [lines,List.length_map]
  exact List.length_filter_le ..

theorem fast_lines (q : Quick Γ Q) (h : Quick Γ H) :
    Makes Γ (fun i => lines (Q i) (H i)) (fun i => (H i).length) :=
  h.chooseMap (p:=fun _ => DF.proper) (m:=fun i (a : DF.Call) => (DF.owner (Q i).1 a.1,a))
    (fun _ _ _ _ _ u => (u.first.eqNat u.second).neg)
    (fun _ _ _ p _ u => ((p.get q).first.lookup u.first (constant _ 0)).pair u)

theorem fast_next (t : Quick Γ T) (w : Quick Γ a) :
    Quick Γ (fun i => readNext (T i) (a i)) :=
  t.lookup (w.first.code w.second) ((constant _ 0).pair (constant _ 0))

theorem fast_needles (t : Quick Γ T) (h : Quick Γ H) :
    Makes Γ (fun i => needles (T i) (H i)) (fun i => (H i).length) :=
  h.map (m:=fun i => writes (T i)) (by
    intro J Δ π a p _ q
    have y := fast_next (p.get t) q
    exact (q.first.code q.second).pair ((q.second.code q.first).pair (y.first.code y.second)))

theorem make_job (q : Quick Γ Q) (l : Quick Γ r) (h : Quick Γ H)
    (z : bounded Γ.size (fun i => (H i).length)) :
    Makes Γ (fun i => start (needles (Q i).2 (H i)) (r i)) (fun i => (H i).length) := by
  apply (fast_needles q.second h).join
  intro J Δ π p w
  exact (make_start w (p.get l) (by simpa [needles] using p.small z)).relax (by intro i; simp [needles])

theorem make_batches (q : Quick Γ Q) (h : Quick Γ H) (l : Quick Γ r)
    (z : bounded Γ.size (fun i => (H i).length)) :
    Makes Γ (fun i => batches (Q i) (H i) (r i)) (fun i => (H i).length) := by
  apply (fast_lines q h).join
  intro J Δ π p w
  apply (w.batch (op:=fun j => job (Q (π j)) (r (π j))) _).relax
  · exact fun _ => line_length ..
  intro K Ω ρ k d m v y
  have e := p.compose d
  exact make_job (e.get q) (e.get l) y ((e.small z).le
    (fun i => Nat.le_trans (bucket_length _) (line_length ..)))

end

end Reach.Wheel
