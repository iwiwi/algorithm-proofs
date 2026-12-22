module
public import Reach.ShadeBuild

@[expose] public section

/-! Signed recompression with the output bound decoupled from input length. -/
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

variable {W : I → Mesh}

structure Compact (Γ : Env I) (W : I → Mesh) (a b : I → Nat) : Prop where
  work : Makes Γ W a
  count : Soft Γ (fun i => length (W i)) b

theorem Compact.stage {X : Type} [Store X] {f : I → X} (p : Makes Γ f a)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I), Link Γ Δ π →
      Quick Δ (fun j => f (π j)) →
      Compact Δ (fun j => W (π j)) (fun j => a (π j)) (fun j => b (π j))) :
    Compact Γ W a b :=
  let t := h _ _ (Link.extend (Γ:=Γ) p.bounded) (Ext.last p.bounded)
  ⟨p.letIn t.work,t.count⟩

theorem Compact.get (u : Compact Γ W a b) (p : Link Γ Δ π) :
    Compact Δ (fun j => W (π j)) (fun j => a (π j)) (fun j => b (π j)) :=
  ⟨p.lift u.work,Soft.reindex p u.count⟩

theorem make_mesh (q : Quick Γ l) (h : Nav Γ c)
    (d : ∀ i, Drawn (c i) (T i) (E i)) (z : ∀ i, Cert (E i) (graph (l i)) (T i)) :
    Compact Γ (fun i => mesh (c i) (l i))
      (fun i => budget (c i) (l i)) (fun i => total (c i)) := by
  have m := make_plainW q h d z
  apply Compact.stage ((make_fields q h).pair m.work)
  intro J Δ π p t
  have v := Soft.reindex p m.count
  have a := make_shade (l:=fun j => l (π j)) (h.get p) t.first t.second false
  have b := make_shade (l:=fun j => l (π j)) (h.get p) t.first t.second true
  exact ⟨(a.work.pair b.work).slow (v.chain (Soft.point (by intro; unfold budget; omega))),
    (a.count.plus b.count).chain v⟩

end Reach.Sweeps
