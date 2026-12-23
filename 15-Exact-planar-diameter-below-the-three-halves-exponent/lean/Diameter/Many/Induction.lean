module

public import Diameter.Many.Drive

@[expose] public section

/-!
# Every reachable search state and its total work
-/

namespace Diameter.Many

open Planar.QCircuit Hub

variable {X : Type} {n L C : Nat}
    {I : Index X n} {get : Service} {Z : X → X → Int}

def Solves (I : Index X n) (L : Nat) (get : Service) (Z : X → X → Int) (C g : Nat) :=
  ∀ (ws : List Layer) (t : Tags) (i : Nat) (k : Array Nat), fuel L i ws ≤ g →
    Valid I L ws → legalTags I t →
    let a := drive I L get g ws t i k
    Good I L Z t i k a.out ws ∧ a.work ≤ charge n L C i ws

theorem subcall {g : Nat} (ih : Solves I L get Z C g)
    {ws : List Layer} {t : Tags} {b : X → Int}
    (v : Valid I L ws) (a : legalTags I t) (u : ∀ x, b x ≤ (L : Int))
    (room : 1+(height L+1)*ws.length ≤ g) (i : Nat) (q : X → Nat) :
    let r := narrow I L t b i q
    let m := drive I L get g ws r.out (height L) (zeros I).out
    (∀ x, Wins L (masked I t L (lower I Z ws)) b x i (q x) (Slots.atKey I m.out x)) ∧
    r.work ≤ fee n (bits n L) ∧ m.work ≤ charge n L C (height L) ws := by
  have e := narrow_spec a u i q
  have h := ih _ _ _ (zeros I).out (by rw [full_fuel];exact room) v e.1
  exact ⟨request_wins e.2.1 (full v h.1),e.2.2,h.2⟩

variable (oracle : ∀ t, legalTags I t → Answers I t L Z (get t).out ∧ (get t).work ≤ C)

include oracle

theorem drive_spec (g : Nat) : Solves I L get Z C g := by
  induction g with
  | zero =>
    intro ws t i k h
    cases ws <;> simp [fuel] at h <;> omega
  | succ g ih =>
    intro ws t i k h v a
    cases ws with
    | nil =>
      rw [drive]
      have := (oracle t a).2
      exact ⟨(oracle t a).1,by rw [Meter.add_work,charge];omega⟩
    | cons w ws =>
      have val : Valid I L ws := fun x q => v x (List.mem_cons_of_mem _ q)
      let b := Slots.atKey I w.2
      let j := Slots.atKey I w.1
      have u (x) : b x ≤ (L : Int) := by
        have := (v w (List.mem_cons_self ..)).2 x
        unfold b;omega
      have space : 1+(height L+1)*ws.length ≤ g := by rw [fuel] at h;omega
      have first := subcall ih val a u space
      have z : (zeros I).work ≤ 2+5*n := fill_cost I _
      have pay := call_cost n L C ws
      unfold shift at pay
      cases i with
      | zero =>
        let r := narrow I L t b 0 (Slots.atKey I k)
        let m := drive I L get g ws r.out (height L) (zeros I).out
        have l := first 0 (Slots.atKey I k)
        rw [drive]
        refine ⟨?_,?_⟩
        · rw [Good]
          intro x
          simp only [bottom,save,Slots.load]
          exact point (fun y => by have := (v w (List.mem_cons_self ..)).2 y;omega) (l.1 x)
        have p : r.work ≤ fee n (bits n L) := l.2.1
        have q : m.work ≤ charge n L C (height L) ws := l.2.2
        have c : (bottom I k L j (Slots.atKey I m.out)).work ≤ 2+5*n := save_cost I _
        change r.work+(zeros I).work+m.work+(bottom I k L j (Slots.atKey I m.out)).work+17 ≤ _
        rw [charge,Nat.mul_one]
        omega
      | succ i =>
        let q := fun x => right (Slots.atKey I k x)
        let r := narrow I L t b i q
        let m := drive I L get g ws r.out (height L) (zeros I).out
        let s := step I k L i j (Slots.atKey I m.out)
        let d := drive I L get g (w::ws) t i s.out
        have l := first i q
        have z' := ih (w::ws) t i s.out (by rw [fuel] at *; omega) v a
        rw [drive]
        refine ⟨?_,?_⟩
        · rw [Good]
          intro x
          have e := z'.1 x
          change Hub.Best _ _ _ _ _ _ (Slots.atKey I s.out x) (Slots.atKey I d.out x) at e
          simp only [s,step,fill,Slots.load] at e
          change Hub.Best _ _ _ _ _ _ _
            (Slots.atKey I (keep I k L i j (Slots.atKey I m.out) d.out).out x)
          simp only [keep,save,Slots.load]
          exact combine (fun y => by have := (v w (List.mem_cons_self ..)).2 y;omega) (l.1 x) e
        have p : r.work ≤ fee n (bits n L) := l.2.1
        have u' : m.work ≤ charge n L C (height L) ws := l.2.2
        have c : s.work ≤ 2+5*n := fill_cost I _
        have ct : d.work ≤ span n L C ws.length*(i+1) := z'.2
        have e : (keep I k L i j (Slots.atKey I m.out) d.out).work ≤ 2+5*n := save_cost I _
        change r.work+(zeros I).work+m.work+s.work+d.work+
          (keep I k L i j (Slots.atKey I m.out) d.out).work+29 ≤ _
        rw [charge,Nat.mul_succ _ (i+1)]
        omega

end Diameter.Many
