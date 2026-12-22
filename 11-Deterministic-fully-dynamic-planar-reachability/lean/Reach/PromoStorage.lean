module
public import Reach.PromoLinks

@[expose] public section

/-! Uniform output size for all internal home links, including instances where the temporary graph is unrelated to the output names. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}
open Word
variable {I J K X Y : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {E F : I → Wave.Arcs} {B L : I → List Nat} {G : I → Rel Nat} {T : I → PredV Nat}
  {P Q : I → Nat → Bool} {pos : I → Nat → Nat} {c : I → Frame Nat}
  {i j x y p n m a b d : I → Nat} {u : I → Bool}

theorem held_path (E : I → Wave.Arcs) (v : bounded Γ.size B) (n : I → Nat) :
    Hub.Held Γ (fun i => pathWire (E i) (B i)) (fun i => size (B i) (n i)) := by
  constructor
  · exact ((held_square v).subset (U:=fun i => direct (E i) (B i))
      (fun _ _ h => (List.mem_filter.mp h).1)).pair
      (bounded.transform (Γ:=Γ) (op:=fun _ x => (x,x)) v (fun _ _ _ _ _ z => z.bound.pair z.bound))
  apply Soft.point
  intro i
  have q : (direct (E i) (B i)).length ≤ (B i).length * (B i).length :=
    Nat.le_trans (List.length_filter_le ..) (square_len _)
  simp only [Hub.volume,pathWire,List.length_map,size,squareCost]; omega

theorem held_half (E : I → Wave.Arcs) (v : bounded Γ.size B) (h : Nav Γ c) :
    Hub.Held Γ (fun i => half (E i) (B i) (c i)) (fun i => size (B i) (total (c i))) := by
  have l (b) : Soft Γ (fun i => size (B i) ((c i).len b))
      (fun i => size (B i) (total (c i))) :=
    Soft.point (fun _ => Nat.le_succ_of_le (Nat.add_le_add_left (each_part ..) _))
  exact ((held_send E (h.visit false) v (h.size false)).more (l false)).plus
    ((held_send E (h.visit true) v (h.size true)).more (l true))

theorem held_rev {A : I → Hub.Wiring} (h : Hub.Held Γ A n) :
    Hub.Held Γ (fun i => Hub.reverse (A i)) n :=
  ⟨h.codes.second.pair h.codes.first,h.count.weaken (by intro; simp [Hub.volume,Hub.reverse,Nat.add_comm])⟩

theorem held_bridge (E : I → Wave.Arcs) (v : bounded Γ.size B) (h : Nav Γ c) :
    Hub.Held Γ (fun i => bridge (E i) (B i) (c i)) (fun i => size (B i) (total (c i))) :=
  (held_path E v _).plus ((held_half E v h).plus (held_rev
    (held_half (fun i => invert (E i)) v h)))

theorem quick_blank (Γ : Env I) : Quick Γ (fun _ => blank) :=
  (empty Γ).pair (empty Γ)

theorem held (E : I → Wave.Arcs) (v : bounded Γ.size B) (h : Nav Γ c) :
    Hub.Held Γ (fun i => supplement (E i) (B i) (c i)) (fun i => size (B i) (total (c i))) := by
  have q := held_bridge E v h
  have t := Ext.last (Γ:=Γ) (v.pair q.codes)
  exact ⟨(t.first.isEmpty.ifTrue (quick_blank _) t.second).bound,q.count.weaken (by
    intro; unfold supplement; split; exact Nat.zero_le _; exact Nat.le_refl _)⟩

end Reach.Promote
