module
public import Reach.PromoSideRun

@[expose] public section

/-! The published row fields refer only to ports, home names and indices. The search graph may have arbitrarily large private identifiers. -/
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

theorem head_le {L : List Nat} {z n : Nat} (h : ∀ i ∈ L, i < n) (v : z ≤ 1) :
    L.headD z ≤ n+1 := by
  cases L with
  | nil => simp [List.headD]; omega
  | cons a l => rw [List.headD_cons]; have := h a (.head _); omega

theorem pattern_small {P : Nat → Bool} {L : List Nat} {n : Nat}
    (h : ∀ i ∈ L, i < n) : (pattern P L).2.1 ≤ n+1 ∧ (pattern P L).2.2 ≤ n+1 :=
  ⟨head_le (fun _ m => h _ (List.mem_filter.mp m).1) (by decide),
    head_le (fun _ m => h _ (List.mem_filter.mp (List.mem_reverse.mp m)).1) (by decide)⟩

theorem held_square (v : bounded Γ.size B) : bounded Γ.size (fun i => square (B i)) :=
  (make_square (Ext.last (Γ:=Γ) v)).bounded

theorem held_bands (E : I → Wave.Arcs) (pos : I → Nat → Nat)
    (v : bounded Γ.size B) (s : Quick Γ n) :
    bounded Γ.size (fun i => bands (E i) (B i) (pos i) (n i)) := by
  simp only [bands_eq]
  apply bounded.transform (Γ:=Γ) (held_square v)
  intro J Δ π x p _ y
  let L j := group (E (π j)) (B (π j)) (pos (π j)) (n (π j)) (x j).2
  let C j := hit (E (π j)) (pos (π j)) (x j).1
  have u j := pattern_small (P:=C j) (L:=L j) (n:=n (π j)) (fun _ m => (group_mem.mp m).1)
  have d := (p.get s).succ.bound
  exact y.first.bound.pair (y.second.bound.pair ((bounded.flag _ _).pair
    ((d.le (fun j => (u j).1)).pair (d.le (fun j => (u j).2)))))

theorem held_dots (E : I → Wave.Arcs) (h : Access Γ pos)
    (v : bounded Γ.size B) (s : Quick Γ n) :
    bounded Γ.size (fun i => dots (E i) (B i) (pos i) (n i)) := by
  have u : bounded Γ.size
      (fun i => (List.range (n i)).filter (owned (E i) (B i) (pos i))) :=
    s.range.bounded.subset (fun _ _ m => (List.mem_filter.mp m).1)
  apply bounded.transform (Γ:=Γ) u
  intro J Δ π x p m y
  refine (h _ _ _ p y).bound.pair (((p.small v).mem ?_).pair y.bound)
  intro j
  obtain ⟨b,t⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp (m j)).2
  simp only [t,Option.getD_some]; exact (selected t).1

theorem held_send (E : I → Wave.Arcs) (h : Access Γ pos) (v : bounded Γ.size B)
    (s : Quick Γ n) :
    Hub.Held Γ (fun i => send (E i) (B i) (pos i) (n i)) (fun i => size (B i) (n i)) := by
  apply Hub.Held.pack index (u:=Prod.fst) (v:=Prod.fst) (fun t => t.first) (fun t => t.first)
    (held_bands E pos v s) (held_dots E h v s)
  · apply Soft.point; intro; exact Nat.le_trans (bands_len ..) (by unfold size squareCost; omega)
  apply Soft.point; intro; exact Nat.le_trans (dots_len ..) (by unfold size; omega)

end Reach.Promote
