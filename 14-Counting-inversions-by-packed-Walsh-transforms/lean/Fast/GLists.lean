module

public import Fast.GOut

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def colsOf (ps : List Point) (qs : List Rectangle) (b : Bank) (i : ℕ) :=
  (planeColumn ps qs b)[i]?.getD 0

def fitsPoint (n : ℕ) (p : Point) := p.1 < 2^(scale n).w ∧ p.2 < 2^(scale n).w

structure Valid (ps : List Point) (qs : List Rectangle) : Prop where
  data : ∀ p ∈ ps, fitsPoint (ps.length+qs.length) p
  boxes : ∀ q ∈ qs, fitsPoint (ps.length+qs.length) q.1 ∧
    fitsPoint (ps.length+qs.length) q.2 ∧ q.1.1 ≤ q.2.1 ∧ q.1.2 ≤ q.2.2

variable {ps : List Point} {qs : List Rectangle} {i j : ℕ} {b : Bank}

theorem cases_four (b : Bank) (h : b.val < 4) :
    b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by
  rcases (show b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 by omega) with e|e|e|e
  · exact .inl (Fin.ext e)
  · exact .inr (.inl (Fin.ext e))
  · exact .inr (.inr (.inl (Fin.ext e)))
  exact .inr (.inr (.inr (Fin.ext e)))

theorem point_values (qs : List Rectangle) (hi : i < ps.length) :
    colsOf ps qs 0 i = ps[i].1 ∧ colsOf ps qs 1 i = ps[i].1 ∧
    colsOf ps qs 2 i = ps[i].2 ∧ colsOf ps qs 3 i = ps[i].2 := by
  simp +decide [colsOf,planeColumn,List.getElem?_append,hi]

theorem query_values (ps : List Point) (hi : i < qs.length) :
    colsOf ps qs 0 (ps.length+i) = qs[i].1.1 ∧ colsOf ps qs 1 (ps.length+i) = qs[i].2.1 ∧
    colsOf ps qs 2 (ps.length+i) = qs[i].1.2 ∧ colsOf ps qs 3 (ps.length+i) = qs[i].2.2 := by
  simp +decide [colsOf,planeColumn,List.getElem?_append,List.getElem?_eq_getElem hi]

theorem column_bound (h : Valid ps qs) (hb : b.val < 4) :
    Bounded (ps.length+qs.length) (colsOf ps qs b) := by
  intro i hi
  by_cases l : i < ps.length
  · obtain ⟨h0,h1,h2,h3⟩ := point_values qs l
    obtain ⟨hx,hy⟩ := h.data _ (List.getElem_mem l)
    rcases cases_four b hb with rfl|rfl|rfl|rfl <;> simp only [h0,h1,h2,h3] <;> assumption
  have eq : ∃ j, j < qs.length ∧ i=ps.length+j := ⟨i-ps.length,by omega,by omega⟩
  obtain ⟨j,hj,rfl⟩ := eq
  obtain ⟨h0,h1,h2,h3⟩ := query_values ps hj
  obtain ⟨⟨hx,hy⟩,⟨hx',hy'⟩,_⟩ := h.boxes _ (List.getElem_mem hj)
  rcases cases_four b hb with rfl|rfl|rfl|rfl <;> simp only [h0,h1,h2,h3] <;> assumption

theorem initial (h : Valid ps qs) :
    Data (ps.length+qs.length) ps.length (colsOf ps qs) (planeStart ps qs) := by
  refine ⟨?_,by omega,?_,fun _ hb => column_bound h hb⟩
  · simp [Count,planeStart,off]
  intro b hb i _
  have hn : b.val ≠ 4 := by omega
  simp [planeStart,off,hn,colsOf]

end Fast.Geo
