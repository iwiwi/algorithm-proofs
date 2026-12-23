module

public import Fast.GLists

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def inside (q : Rectangle) (p : Point) : ℕ :=
  if q.1.1 ≤ p.1 ∧ p.1 ≤ q.2.1 ∧ q.1.2 ≤ p.2 ∧ p.2 ≤ q.2.2 then 1 else 0

theorem sum_inside (ps : List Point) (q : Rectangle) :
    inRectangle ps q = total ps.length (fun i => inside q (ps[i]?.getD (0,0))) := by
  induction ps with
  | nil => simp [inRectangle]
  | cons p ps ih =>
    rw [List.length_cons,total_tail]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ,← ih]
    simp only [inRectangle,List.filter_cons,decide_eq_true_eq,inside]
    split <;> simp [Nat.add_comm]

theorem box_step (p : Point) (q : Rectangle) (hx : q.1.1 ≤ q.2.1) (hy : q.1.2 ≤ q.2.2) :
    (if passes false p.1 q.2.1 ∧ passes false p.2 q.2.2 then 1 else 0) +
    (if passes true p.1 q.1.1 ∧ passes true p.2 q.1.2 then 1 else 0) =
    inside q p + (if passes true p.1 q.1.1 ∧ passes false p.2 q.2.2 then 1 else 0) +
      (if passes false p.1 q.2.1 ∧ passes true p.2 q.1.2 then 1 else 0) := by
  simp [inside,passes]
  split_ifs <;> omega

variable {ps : List Point} {qs : List Rectangle}

theorem rectangle (h : Valid ps qs) {i : ℕ} (hi : i < qs.length) :
    included ps.length (colsOf ps qs) (ps.length+i) = inRectangle ps qs[i] := by
  let j := ps.length+i
  let a := colsOf ps qs
  have e : corner ps.length false false (a 1) (a 3) j +
      corner ps.length true true (a 0) (a 2) j = inRectangle ps qs[i] +
      corner ps.length true false (a 0) (a 3) j +
      corner ps.length false true (a 1) (a 2) j := by
    rw [sum_inside]
    unfold corner
    simp only [←total_add]
    apply total_congr
    intro u hu
    obtain ⟨a0,a1,a2,a3⟩ := point_values qs hu
    obtain ⟨b0,b1,b2,b3⟩ := query_values ps hi
    obtain ⟨_,_,hx,hy⟩ := h.boxes _ (List.getElem_mem hi)
    dsimp only [a,j]
    simp only [a0,a1,a2,a3,b0,b1,b2,b3,List.getElem?_eq_getElem hu,Option.getD_some]
    exact box_step ps[u] qs[i] hx hy
  unfold included
  dsimp only [a,j] at e
  rw [e]
  omega

theorem completed (h : Valid ps qs) :
    ∃ v, Step (ps.length+qs.length) program (init (ps.length+qs.length))
      (planeStart ps qs) v (factor*unitTime (ps.length+qs.length)) ∧
        ∀ i, ∀ hi : i < qs.length, v 5 i = inRectangle ps qs[i] := by
  obtain ⟨v,hv,ev⟩ := program_run (initial h)
  refine ⟨v,hv,fun i hi => (ev i ?_).trans (rectangle h hi)⟩
  simpa using hi

end Fast.Geo
