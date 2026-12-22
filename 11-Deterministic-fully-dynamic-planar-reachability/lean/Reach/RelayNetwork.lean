module
public import Reach.RelayCover

@[expose] public section

/-! The two data fields kept for each class. Signed and additional incidences are compiled in separate private namespaces. -/
namespace Reach.Relay
open Alg Sweeps Signs Contours Promote Flux Tape
variable {X E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {A : X → Signal Nat} {D : PredV (Dart E)}
  {T U : PredV Nat} {G C Z : Rel Nat} {K : X → Rel Nat} {H : X → PredV Nat}
  {l : List Arc} {x y i j : Nat} {B : List Nat} {W : Mesh} {M : Hub.Wiring}

abbrev Entry := Mesh × Hub.Wiring
def null : Entry := (Rails.empty,Promote.blank)
def wires (e : Entry) : List Mesh := [e.1,(e.2,e.2)]
def wiresOf (v : List Entry) := v.flatMap wires
def relation (e : Entry) := add (plain (net e.1)) (Hub.link e.2)
def network (l : List Arc) (v : List Entry) :=
  forget (Sockets.assemble l (wiresOf v))

theorem exact_entry {N : Net Nat} (h : Weld.Holds N T W)
    (t : Additional (plain N) T B M) :
    relation (W,M) = clip (plain N) (opened T B) := by
  funext x y; apply propext
  simp only [relation,add,h.exact x y,t x y,clip,Promote.opened]
  grind

theorem from_wires (e : Entry) :
    (∃ W ∈ wires e, plain (net W) x y) ↔ relation e x y := by
  have h : plain (net (e.2,e.2)) x y ↔ Hub.link e.2 x y := by
    rw [Sockets.net_plain]; simp [channel]
  simp [wires,h,relation,add]

variable {v : List Entry} {R : X → Entry}

theorem material (l) (w : ∀ e, e ∈ v ↔ ∃ i, R i = e) :
    plain (Sockets.union l (wiresOf v)) =
      add (Brush.present l) (join (fun i => relation (R i))) := by
  funext x y; apply propext
  constructor
  · rintro ⟨u,b,h|⟨W,m,t⟩⟩
    · exact .inl ⟨u,b,h⟩
    obtain ⟨e,a,k⟩ := List.mem_flatMap.mp m
    obtain ⟨i,rfl⟩ := (w e).mp a
    exact .inr ⟨i,(from_wires _).mp ⟨W,k,u,b,t⟩⟩
  rintro (⟨u,b,h⟩|⟨i,h⟩)
  · exact ⟨u,b,.inl h⟩
  obtain ⟨W,m,u,b,t⟩ := (from_wires _).mpr h
  exact ⟨u,b,.inr ⟨W,List.mem_flatMap.mpr ⟨R i,(w _).mpr ⟨i,rfl⟩,m⟩,t⟩⟩

theorem computed (w : ∀ e, e ∈ v ↔ ∃ i, R i = e) (t : Brush.present l = C)
    (q : near C Sockets.real) (j : ∀ i, near (relation (R i)) Sockets.real)
    (s : Sockets.real x) (u : Sockets.real y) :
    Path (Wave.arc (network l v)) x y ↔
      Path (add C (join (fun i => relation (R i)))) x y := by
  have b := (material l w).trans (congrArg (fun H => add H _) t)
  have g : Sockets.Pure (Sockets.union l (wiresOf v)) := by
    rintro ⟨x,a⟩ ⟨y,d⟩ r
    have h : plain (Sockets.union l (wiresOf v)) x y := ⟨a,d,r⟩
    rw [b] at h
    rcases h with h|⟨i,h⟩
    · exact q _ _ h
    exact j i _ _ h
  rw [network,forget_eq,←Sockets.paths g s u,b]

end Reach.Relay
