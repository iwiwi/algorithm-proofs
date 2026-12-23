module

public import Fast.VRestrict

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

/-- Attach the saved data after the local memory interval. -/
def splice (s : ℕ) (m v : Heap) : Heap :=
  fun b i => if i < s then m b i else v b i

def Same (s : ℕ) (m v : Heap) := ∀ b i, i < s → v b i = m b i

def Keep (s : ℕ) (m v : Heap) := ∀ b i, s ≤ i → v b i = m b i

variable {w s S n : ℕ} {m v u : Heap} {r : Tape} {e : E} {p : Code} {x t : ℕ}

theorem Same.up {b : Bank} (h : Same s m v) (l : x < s) : v b x = m b x :=
  h b x l

theorem Keep.then (h : Keep s m v) (g : Keep s v u) : Keep s m u :=
  fun b i l => (g b i l).trans (h b i l)

theorem eval_bigger (hs : s ≤ S) (v : Heap) (h : Eval w s r m e x) :
    Eval w S r (splice s m v) e x := by
  induction h with
  | lit h => exact .lit h
  | reg h => exact .reg h
  | read _ hi hw ih => exact ih.load (hi.trans_le hs) (ite_eq_left hi) hw
  | bin _ _ ho hw ih ig => exact .bin ih ig ho hw

theorem splice_wr (v m : Heap) (b : Bank) {i : ℕ} (hi : i < s) (x : ℕ) :
    wr (splice s m v) b i x = splice s (wr m b i x) v := by
  funext c k
  by_cases he : c=b
  · subst c
    by_cases hk : k=i
    · subst k; simp [splice,hi]
    simp [splice,wr,put,hk]
  simp [splice,wr,put,he]

theorem run_bigger (hs : s ≤ S) (v : Heap) (h : Run w s p r m u t) :
    Run w S p r (splice s m v) (splice s u v) t := by
  induction h with
  | skip => exact .skip
  | store ha hi hx =>
    rw [← splice_wr v _ _ hi]
    exact .store (eval_bigger hs v ha) (hi.trans_le hs) (eval_bigger hs v hx)
  | seq _ _ ih ig => exact ih.seq ig
  | bind he _ ih => exact .bind (eval_bigger hs v he) ih
  | yes he hk _ ih => exact .yes (eval_bigger hs v he) hk ih
  | no he _ ih => exact .no (eval_bigger hs v he) ih
  | «repeat» ms ts he h0 hk _ ih =>
    exact .repeat (fun j => splice s (ms j) v) ts (eval_bigger hs v he)
      (by rw [h0]) (by rw [hk]) ih
  | more _ ht ih => exact ih.more ht

theorem use_local {d : ℕ} (hs : s ≤ d) (hd : d ≤ S) (hv : Same s m v)
    (h : Run w s p r m u t) :
    ∃ z, Run w S p r v z t ∧ Same s u z ∧ Keep d v z := by
  have e : splice s m v = v := by
    funext b i
    by_cases hi : i < s
    · exact (ite_eq_left hi).trans (hv b i hi).symm
    exact ite_eq_right hi
  refine ⟨_,e ▸ run_bigger (hs.trans hd) v h,?_,?_⟩
  · intro b i hi; exact ite_eq_left hi
  intro b i hi
  exact ite_eq_right (by omega)

end Fast.Geo
