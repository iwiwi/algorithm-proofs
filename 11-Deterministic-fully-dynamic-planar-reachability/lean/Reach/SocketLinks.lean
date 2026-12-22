module
public import Reach.SocketGraph

@[expose] public section

/-! Materialization cost per signed mesh, counting all incidences whether or not matched. -/
namespace Reach.Sockets
open Alg Contours Signs Sweeps
variable {n i j k x y z : Nat} {a b d : Bool} {L M : List Mesh} {W U : Mesh}
  {l r : List Arc} {p q s t : Sheet Nat} {T : PredV Nat} {E H : Net Nat}
  {f g : Nat → Bool} {c : Frame Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {L : I → List Mesh} {W : I → Mesh} {A : I → Hub.Wiring}
  {i j x y : I → Nat} {b : I → Bool} {f : I → Nat → Bool}
  {c : I → Contours.Frame Nat} {E : I → Net Nat} {T : I → PredV Nat}

theorem safe_fast (q : Quick Γ x) : Quick Γ (fun j => safe (x j)) :=
  (((q.mod (constant _ 2)).eqNat (constant _ 0)).ifTrue q (constant _ 0)).congr
    (by intro j; simp [safe])

theorem hidden_fast (r : Quick Γ i) (b : Bool) (t : Quick Γ j) :
    Quick Γ (fun k => hidden (i k) b (j k)) :=
  ((constant _ 2).mul ((r.code (constant _ b.toNat)).code t)).succ

theorem links_length (i b W) : (links i b W).length = Hub.volume (channel W b) := by
  simp [links,Hub.volume]

theorem arms_length (t : Mesh × Nat) : (arms t).length = Sweeps.length t.1 := by
  simp [arms,links_length,channel,Sweeps.length]

theorem channel_fast (w : Quick Γ W) (b : Bool) : Quick Γ (fun k => channel (W k) b) := by
  cases b
  · exact w.first
  exact w.second

theorem make_links (w : Quick Γ W) (r : Quick Γ i) (b : Bool) :
    Makes Γ (fun k => links (i k) b (W k)) (fun k => Hub.volume (channel (W k) b)) := by
  have t := channel_fast w b
  apply Hub.combine
  · exact (t.first.map (m:=fun k => first (i k) b) (fun _ _ _ p _ z =>
      (safe_fast z.first).pair ((hidden_fast (p.get r) b z.second).pair (flag _ b)))).relax
      (fun _ => Nat.le_add_right ..)
  · exact (t.second.map (m:=fun k => last (i k) b) (fun _ _ _ p _ z =>
      (hidden_fast (p.get r) b z.second).pair ((safe_fast z.first).pair (flag _ false)))).relax
      (fun _ => Nat.le_add_left ..)
  exact Soft.point (by intro k; simp [Hub.volume]; omega)

theorem make_arms {t : I → Mesh × Nat} (a : Quick Γ t) :
    Makes Γ (fun k => arms (t k)) (fun k => Sweeps.length (t k).1) := by
  apply Hub.combine
  · exact (make_links a.first a.second false).relax (fun _ => Nat.le_add_right ..)
  · exact (make_links a.first a.second true).relax (fun _ => Nat.le_add_left ..)
  exact Soft.point (by intro k; simp [links_length,Sweeps.length,channel]; omega)

end Reach.Sockets
