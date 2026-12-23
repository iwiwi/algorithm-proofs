module

public import Fast.GFour

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

variable {n r i : ℕ} {m u : Heap} {cols : Bank → Tape} {f : Tape} {b : Bank}

theorem answer_read (h : Answers n r b f m) (le : r ≤ n) (hc : Count n m r)
    (hu : Only 5 m u) (hi : i < n-r) (hb : b ≠ 5) (hf : f (r+i) ≤ r) :
    Read n (source n i) u (high b query) (f (r+i)) := by
  have l : r+i < n := by omega
  have hc' : Count n u r := (congrFun (hu 4 (by decide)) _).trans hc
  have e := (hc'.read (i:=i) le).add (ec (low (by omega))) (small (low l.le))
  exact fetch (source_zero _ _) e l.le
    ((congrFun (hu b hb) _).trans (h _ (by omega) l)) (small (low (hf.trans le)))

theorem output_run (h : Four n r cols m) :
    ∃ v, Step n packOut (init n) m v (120*unitTime n) ∧
      ∀ i, i < n-r → v 5 i = included r cols (r+i) := by
  have cnt : Read n (init n) m (.read 4 base) r :=
    (es (show init n 0=n from rfl)).load (by unfold off cap; omega) h.points (small (low h.le))
  have len := (en (show init n 0=n from rfl)).sub cnt
  have ev (i : ℕ) (hi : i < n-r) (u : Heap) (hu : Only 5 m u) :
      Read n (source n i) u combineE (included r cols (r+i)) := by
    have a := answer_read h.uu h.le h.points hu hi (by decide) (corner_le ..)
    have c := answer_read h.ll h.le h.points hu hi (by decide) (corner_le ..)
    have d := answer_read h.lu h.le h.points hu hi (by decide) (corner_le ..)
    have g := answer_read h.ul h.le h.points hu hi (by decide) (corner_le ..)
    have hn : n+n < cap n := by unfold cap; omega
    exact ((a.add c (small ((Nat.add_le_add ((corner_le ..).trans h.le)
      ((corner_le ..).trans h.le)).trans_lt hn))).sub d).sub g
  obtain ⟨v,hv,hw⟩ := write_vector (r0:=1) (b:=5) (d:=0) (a:=cur) (f:=combineE)
    (fun i : Fin (n-r) => included r cols (r+i.val)) len
    (fun i u hu _ => by
      simp only [zero_add]
      have l := low (i.isLt.le.trans (Nat.sub_le _ _))
      exact ⟨ec l,l,ev i.val i.isLt u hu⟩)
    (c:=120*unitTime n) (by
      have := covered n
      simp [combineE,query,cur,high,base,E.cost]; omega)
  exact ⟨v,hv,fun i hi => by simpa using hw.atIndex ⟨i,hi⟩⟩

def program := four ▷ packOut
abbrev factor := sumFee fourFee 120

theorem add_shift : program.addShift := ⟨four_add,output_add⟩

theorem program_run (h : Data n r cols m) :
    ∃ v, Step n program (init n) m v (factor*unitTime n) ∧
      ∀ i, i < n-r → v 5 i = included r cols (r+i) := by
  obtain ⟨u,hu,a⟩ := four_run h
  obtain ⟨v,hv,ev⟩ := output_run a
  exact ⟨v,combine hu hv,ev⟩

theorem bound (n c : ℕ) :
    (c*unitTime n)^4*((scale n).K.log2+1) ≤ c^4*limit n (scale n).K := by
  rw [mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Vec.time n)

theorem natural (n c : ℕ) :
    let K := n.log2+1
    let H := K.log2+1
    let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
    Nat.pow (c*unitTime n) 4 * H ≤ Nat.pow c 4 * (Nat.pow (n+1) 4 * Nat.pow K 2 *
      Nat.pow 2 J) := bound n c

end Fast.Geo
