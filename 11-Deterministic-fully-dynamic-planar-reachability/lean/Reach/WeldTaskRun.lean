module
public import Reach.WeldTask

@[expose] public section

/-! All counts for the production of signed inputs include filtered-out cards and both shifted channels. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S P : I → Bay.Sheet} {B : I → Task} {f : I → Nat → Bool} {v : I → List Entry}
  {C : I → Cards} {T : I → PredV Nat} {G : I → Net Nat} {n : I → Nat}

theorem build_cards (s : Quick Γ P) (q : Quick Γ (fun i => Bay.gear (S i)))
    (e : ∀ i, Bay.Usable (S i)) :
    Makes Γ (fun i => (P i).map (card (S i))) (fun i => (P i).length) :=
  s.map (m:=fun i => card (S i)) (fun _ _ _ p _ t =>
    t.first.pair (t.second.second.second.first.pair
      (t.second.second.second.second.first.pair (Bay.fast_sample (p.get q) (fun _ => e _) t))))

theorem make_issued (c : Quick Γ C) (q : Access Γ f) :
    Makes Γ (fun i => issued (f i) (C i)) (fun i => (C i).length) :=
  c.chooseMap (p:=fun i (t : Card) => f i t.1) (m:=fun _ => Prod.snd)
    (fun _ _ _ h _ t => q _ _ _ h t.first) (fun _ _ _ _ _ t => t.second)

theorem make_shifted (q : Quick Γ v) :
    Makes Γ (fun i => (v i).map shifted)
      (fun i => tally (fun t => Sweeps.length t.2) (v i)) :=
  q.thread (op:=fun _ => shifted) (w:=fun _ (t : Entry) => Sweeps.length t.2)
    (fun _ _ _ _ _ t => Sockets.make_adapt t.second t.first)

theorem incidence_size (v : List Entry) :
    tally Sweeps.length (v.map shifted) ≤ 2*tally (fun t => Sweeps.length t.2) v := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    rw [List.map_cons,tally_cons,tally_cons,shifted,Sockets.adapt,Sockets.shift_length]
    omega

theorem work_size (f B) :
    Sockets.work (issued f B.1) (B.2.map shifted) ≤ 2*price B := by
  rw [Sockets.work,issued,List.length_map,price]
  have l := incidence_size B.2
  have u := List.length_filter_le (fun t : Card => f t.1) B.1
  omega

theorem make_input (t : Quick Γ B) (q : Access Γ f) (z : bounded Γ.size (fun i => (B i).2.length)) :
    Makes Γ (fun i => input (f i) (B i)) (fun i => price (B i)) := by
  let n i := price (B i)
  apply (((make_issued t.first q).relax (b:=n) (fun _ => Nat.le_add_right ..)).pair
    ((make_shifted t.second).relax (fun _ => Nat.le_add_left ..))).join
  intro J Δ π p k
  apply (Sockets.make_assemble k.first k.second ((p.small z).le (by intro; simp))).slow
  exact ((tinyConst _ 2).multiplied (fun j => n (π j))).weaken
    (fun j => work_size _ _)

end Reach.Weld
