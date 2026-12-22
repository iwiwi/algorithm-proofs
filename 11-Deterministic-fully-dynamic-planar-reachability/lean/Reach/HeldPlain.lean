module
public import Reach.HubHeld

@[expose] public section

/-! Uniform terminal-only bounds for the projected sparse relation. All quantified input graphs may have unrelated private names. -/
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

theorem held_within (g : Quick Γ n) (h : Access Γ pos)
    (f : ∀ i, Family (Real (present (l i)) (pos i) (n i))) :
    Hub.Held Γ (fun i => within (n i) (pos i) (l i)) n := by
  have d : bounded Γ.size (fun i => diagonal (n i) (pos i) (l i)) := by
    obtain ⟨k,w⟩ := g.bound.common g.bound
    apply bounded.list
    exact ⟨k,fun i _ m => paper_valid (f i) (origin ..) (w i).1 (w i).2.1 m⟩
  have p := Link.extend (Γ:=Γ) d
  have t := make_wires (pos:=pos) (h.get p) (p.get g) (Ext.last d) (diagonal_small (g.keep d) f)
  exact ⟨t.work.bounded,t.count⟩

theorem held_box (l : I → List Arc) (pos : I → Nat → Nat) (x : I → Nat)
    (g : bounded Γ.size n) (b : Bool) :
    bounded Γ.size (fun i => Code.boxes (l i) (pos i) (n i) (x i) b) := by
  obtain ⟨k,w⟩ := g.common g
  exact ⟨k,fun i => range_valid (w i).1 (Code.bounds ..)
    (fun _ u => Nat.lt_trans u.1 (w i).2.1)⟩

theorem held_acrossL (h : Nav Γ c) (u b : Bool)
    (k : ∀ i, (v i).length ≤ (c i).len u) (l : I → List Arc) :
    bounded Γ.size (fun i => acrossL (c i) (l i) (v i) u b) := by
  have p := (h.size u).bound.le k
  unfold acrossL
  apply bounded.transform (Γ:=Γ) (h.size (!u)).range.bounded
  intro J Δ π x q _ t
  have y := h.visit (!u) _ _ _ q t
  exact y.bound.pair ((bounded.constant _ 0).pair
    (held_box (Γ:=Δ) _ _ _ (q.small p) b))

theorem held_acrossB (h : Nav Γ c) (u b : Bool) (l : I → List Arc) :
    Hub.Held Γ (fun i => acrossB (c i) (l i) (Code.exposed (c i) (l i) u) u b)
      (fun i => total (c i)) := by
  let v i := Code.exposed (c i) (l i) u
  have r : bounded Γ.size v :=
    (h.size u).range.bounded.subset (fun _ _ m => (List.mem_filter.mp m).1)
  have y := make_acrossR (h.get (Link.extend (Γ:=Γ) r)) (Ext.last r) u (fun _ => exposed_size ..)
  apply Hub.Held.pack test (u:=Prod.fst) (v:=Prod.fst) (fun q => q.first) (fun q => q.first)
    (held_acrossL h u b (v:=v) (fun _ => exposed_size ..) l) y.bounded
  · exact Soft.point (by intro; simp [acrossL]; exact Nat.le_succ_of_le (each_part ..))
  exact Soft.point (by
    intro; simp [acrossR]
    exact Nat.le_succ_of_le (Nat.le_trans (exposed_size ..) (each_part ..)))

theorem held_plain (h : Nav Γ c)
    (d : ∀ i, Drawn (c i) (T i) (E i)) (z : ∀ i, Cert (E i) (graph (l i)) (T i)) :
    Hub.Held Γ (fun i => plainW (c i) (l i)) (fun i => total (c i)) := by
  have p (u : Bool) := (held_within (pos:=fun i => (c i).port u) (l:=l)
    (h.size u) (h.visit u) (fun i => Code.sourceRows (d i) (z i) _)).more
      (b:=fun i => total (c i)) (Soft.point (fun _ => Nat.le_succ_of_le (each_part ..)))
  have t (u) := (held_acrossB h u false l).plus (held_acrossB h u true l)
  exact ((p false).plus (t true)).plus ((t false).plus (p true))

end Reach.Sweeps
