module
public import Reach.HeldPlain

@[expose] public section

/-! A closed bound for repeated calls. The size and validity hypotheses mention the contour representation only, even when the input graph uses arbitrary natural-number names. -/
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

variable {W : I → Hub.Wiring}

theorem held_rect (h : Nav Γ c) (l : I → List Arc) {A : I → Wave.Arcs} (y : bounded Γ.size A) :
    bounded Γ.size (fun i => (A i).map (rect (c i) (l i))) := by
  apply bounded.transform (Γ:=Γ) y
  intro J Δ π x q _ t
  have e (u b : Bool) :
      bounded Δ.size (fun j => Code.field (c (π j)) (l (π j)) (x j).1 u b) := by
    have k := held_box (Γ:=Δ) (fun j => l (π j)) (fun j => (c (π j)).port u)
      (fun j => (x j).1) (q.small (h.size u).bound) b
    cases u <;> exact k
  exact t.first.bound.pair (t.second.bound.pair (((e false false).pair (e false true)).pair
    ((e true false).pair (e true true))))

theorem held_shade (h : Nav Γ c) (l : I → List Arc) (b : Bool)
    (u : Hub.Held Γ W (fun i => total (c i))) :
    Hub.Held Γ (fun i => shade (c i) (l i) (W i) b) (fun i => total (c i)) := by
  have m : bounded Γ.size (fun i => (W i).2.map (pin (c i))) :=
    bounded.transform (Γ:=Γ) (op:=fun i => pin (c i)) u.codes.second
      (fun _ _ _ q _ t => (read_pin (h.get q) t).bound)
  apply Hub.Held.pack (bitIndex b) (u:=Prod.fst) (v:=Prod.fst) (fun q => q.first) (fun q => q.first)
    (held_rect h l u.codes.first) m
  · exact u.count.weaken (by intro; simp [Hub.volume])
  exact u.count.weaken (by intro; simp [Hub.volume])

theorem held_mesh (h : Nav Γ c)
    (d : ∀ i, Drawn (c i) (T i) (E i)) (z : ∀ i, Cert (E i) (graph (l i)) (T i)) :
    bounded Γ.size (fun i => mesh (c i) (l i)) ∧
      Soft Γ (fun i => length (mesh (c i) (l i))) (fun i => total (c i)) := by
  have m := held_plain h d z
  have p := held_shade h l false m
  have q := held_shade h l true m
  exact ⟨p.codes.pair q.codes,p.count.plus q.count⟩

end Reach.Sweeps
