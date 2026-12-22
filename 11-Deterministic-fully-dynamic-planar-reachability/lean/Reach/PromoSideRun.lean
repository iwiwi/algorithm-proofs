module
public import Reach.PromoSquareRun

@[expose] public section

/-! Constructing the compressed links for a side. No oracle for a row or a contour is used. -/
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

theorem make_bands (q : Quick Γ E) (v : Quick Γ B) (h : Access Γ pos) (s : Quick Γ n) :
    Makes Γ (fun i => bands (E i) (B i) (pos i) (n i))
      (fun i => fee (E i) (B i) (n i)) := by
  apply ((make_square v).relax (b:=fun i => fee (E i) (B i) (n i)) (fun _ => square_le ..)).join
  intro J Δ π p l
  apply Makes.congr _ (fun _ => (bands_eq ..).symm)
  exact (l.thread (op:=fun j t => band (E (π j)) (B (π j)) (pos (π j)) (n (π j)) t.1 t.2)
    (w:=fun j _ => sweep (E (π j)) (B (π j)) (n (π j)))
    (fun _ _ _ w _ t => make_band ((p.compose w).get q) ((p.compose w).get v)
      (h.get (p.compose w)) ((p.compose w).get s) t.first t.second)).relax
        (fun _ => price_bound ..)

theorem make_dots (q : Quick Γ E) (v : Quick Γ B) (h : Access Γ pos) (s : Quick Γ n) :
    Makes Γ (fun i => dots (E i) (B i) (pos i) (n i))
      (fun i => sweep (E i) (B i) (n i)) := by
  apply (((make_first q v).relax (b:=fun i => sweep (E i) (B i) (n i))
    (by intro; simp only [sweep]; omega)).pair
      (s.range.relax (by intro; simp only [sweep]; omega))).join
  intro J Δ π p l
  apply (l.second.chooseMap (p:=fun j => owned (E (π j)) (B (π j)) (pos (π j)))
    (m:=fun j => dot (E (π j)) (B (π j)) (pos (π j))) ?_ ?_).relax
  · intro; rw [List.length_range]; unfold sweep; omega
  · exact fun _ _ _ w _ t => ((w.get l.first).get (h _ _ _ (p.compose w) t)).isSome
  intro K Ω ρ x w _ t
  have y := h _ _ _ (p.compose w) t
  exact y.pair (((w.get l.first).lookup y (constant _ 0)).pair t)

theorem make_send (q : Quick Γ E) (v : Quick Γ B) (h : Access Γ pos) (s : Quick Γ n) :
    Makes Γ (fun i => send (E i) (B i) (pos i) (n i))
      (fun i => fee (E i) (B i) (n i)) := by
  apply ((make_bands q v h s).pair ((make_dots q v h s).relax (fun _ => sweep_le ..))).join
  intro J Δ π p l
  exact (Hub.pack index (u:=Prod.fst) (v:=Prod.fst) (fun w => w.first) (fun w => w.first)
    l.first l.second (Soft.point (fun j => Nat.le_succ_of_le
      (Nat.le_trans (bands_len ..) (Nat.le_trans (Nat.le_add_right ..) (square_le ..)))))
    (Soft.point (fun j => Nat.le_succ_of_le (Nat.le_trans (dots_len ..)
      (Nat.le_trans (by unfold sweep; omega) (sweep_le ..)))))).work

theorem make_pathWire (q : Quick Γ E) (v : Quick Γ B) (n : I → Nat) :
    Makes Γ (fun i => pathWire (E i) (B i)) (fun i => fee (E i) (B i) (n i)) :=
  (make_direct q v n).pair
    ((v.map (m:=fun _ x => (x,x)) (fun _ _ _ _ _ t => t.pair t)).relax (fun _ =>
      Nat.le_trans (Nat.le_add_left ..) (square_le ..)))

end Reach.Promote
