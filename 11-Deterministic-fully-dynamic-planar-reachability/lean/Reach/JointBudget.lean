module
public import Reach.JointTree

@[expose] public section

/-! One common reserve for the cuts of a frontier. This bound permits a fixed hierarchy for the entire phase. -/
namespace Reach.Decrement
open Flux Portal Boundary
variable {P V E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r : V} {level : V → Nat} {R : Nat} {s : State V E} {U : List P} {W : List V}

def Joint (p : Ends P E) (L F : List E) (t : PredV E) (w : Nat) :=
  ∀ b : Signal P, ∀ k, Budget (fun e => t e ∧ cut p b e) k →
    Budget (fun e => e ∈ L ∧ e ∉ F ∧ cut p b e) (k*w)

theorem Valid.joint [DecidableEq P] [DecidableEq V] (h : Valid d L F r level R s) (map : Sphere p d L U W)
    (none : ∀ e, ¬s.X e) : Joint p L F (tree L s) (1+2*R) := by
  classical
  exact fun b _ f => (small_cut h map b f).sub (Nat.le_refl _)
    (fun e t => ⟨⟨t.1,none e⟩,t.2⟩)

variable {t : PredV E} {w k : Nat}

theorem Joint.frontier (h : Joint p L F t w) (C : List (Signal P))
    (out : ∀ b ∈ C, Budget (fun e => t e ∧ cut p b e) k) :
    Budget (fun e => e ∈ L ∧ ∃ b ∈ C, cut p b e) (F.length+C.length*(k*w)) := by
  have v : Budget (fun e => e ∈ F) F.length := ⟨F,Nat.le_refl _,fun _ m => m⟩
  apply (v.union (Budget.many C (fun b e => e ∈ L ∧ e ∉ F ∧ cut p b e)
    (fun b m => h b k (out b m)))).sub (Nat.le_refl _)
  rintro e ⟨l,b,m,c⟩
  by_cases g : e ∈ F
  · exact .inl g
  exact .inr ⟨b,m,l,g,c⟩

def meetsReserve (p : Ends P E) (F : List E) (b : Signal P) (e : E) :=
  e ∈ F ∧ (b (p e).1 = true ∨ b (p e).2 = true)

theorem Joint.local_bound (h : Joint p L F t w) (b : Signal P)
    (out : Budget (fun e => t e ∧ cut p b e) k) {u : Nat}
    (m : Budget (meetsReserve p F b) u) :
    Budget (fun e => e ∈ L ∧ cut p b e) (k*w+u) := by
  apply ((h b k out).union m).sub (Nat.le_refl _)
  rintro e ⟨l,f⟩
  by_cases g : e ∈ F
  · exact .inr ⟨g,by unfold cut at f; grind⟩
  exact .inl ⟨l,g,f⟩

end Reach.Decrement
