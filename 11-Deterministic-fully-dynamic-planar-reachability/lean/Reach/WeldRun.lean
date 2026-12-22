module
public import Reach.WeldTaskRun

@[expose] public section

/-! Soft linear time in the incident data and parent width, with word and size bounds independent of the incoming task. -/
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

theorem make_merge (t : Quick Γ B) (q : Access Γ f)
    (z : bounded Γ.size (fun i => (B i).2.length))
    (a : Quick Γ (fun i => Bay.seatsOf (S i))) (h : ∀ i, Valid (S i) (f i) (B i) (G i) (T i)) :
    Compact Γ (fun i => merge (S i) (f i) (B i)) (fun i => price (B i) + width (S i))
      (fun i => width (S i)) := by
  apply Compact.stage ((make_input t q z).relax
    (b:=fun i => price (B i) + width (S i)) (fun _ => Nat.le_add_right ..))
  intro J Δ π p r
  have a0 := Bay.nav (S:=S) a (fun _ => (h _).usable.once)
  have v := make_mesh r (a0.get p) (E:=fun j => G (π j)) (T:=fun j => T (π j))
    (fun _ => (h _).draw) (fun _ => (h _).signed)
  refine ⟨v.work.slow ?_,v.count⟩
  apply ((tinyConst _ 2).multiplied _).weaken
  intro j
  have u := Nat.le_trans (Sockets.size_assemble ..) (work_size (f (π j)) (B (π j)))
  simp only [Sweeps.budget,width,input]
  omega

theorem merge_words (a : Quick Γ (fun i => Bay.seatsOf (S i)))
    (h : ∀ i, Valid (S i) (f i) (B i) (G i) (T i)) :
    bounded Γ.size (fun i => merge (S i) (f i) (B i)) ∧
    Soft Γ (fun i => Sweeps.length (merge (S i) (f i) (B i))) (fun i => width (S i)) :=
  held_mesh (Bay.nav (S:=S) a (fun _ => (h _).usable.once)) (T:=T) (E:=G)
    (l:=fun i => input (f i) (B i)) (fun i => (h i).draw) (fun i => (h i).signed)

end Reach.Weld
