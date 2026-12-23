module

public import Fast.VCompute

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- A syntactic upper bound on bank numbers written by a program. -/
def top : Code → ℕ
  | .skip => 0
  | .store b _ _ => b.val
  | .seq p q | .branch _ p q => max (top p) (top q)
  | .bind _ _ p | .repeat _ _ p => top p

variable {w s t : ℕ} {p : Code} {m u : Heap} {r : Tape} {j : Bank} {q : Modulus}

theorem untouched (h : Run w s p r m u t) (e : top p < j.val) : u j=m j := by
  induction h with
  | skip => rfl
  | store _ _ _ =>
    exact wr_other (by intro hh; subst j; simp [top] at e)
  | seq _ _ h1 h2 =>
    simp only [top,max_lt_iff] at e
    exact (h2 e.2).trans (h1 e.1)
  | bind _ _ h => exact h e
  | yes _ _ _ h => exact h (max_lt_iff.mp e).1
  | no _ _ h => exact h (max_lt_iff.mp e).2
  | @«repeat» _ _ _ _ _ _ k ms ts _ hs hf _ ih =>
    have f (i : ℕ) (hi : i ≤ k) : ms i j=ms 0 j := by
      induction i with
      | zero => rfl
      | succ i hi' => exact (ih i hi e).trans (hi' (by omega))
    simpa only [hs,hf] using f k le_rfl
  | more _ _ h => exact h e

def library : Library := [(22,replaceRow.term),(23,replaceCarry.term)] ++ books

set_option maxRecDepth 4096 in
theorem valid_library : good library := by
  simp only [library,books,core,List.cons_append,List.nil_append,good,includes,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil]
  repeat' first | apply And.intro | decide

structure Ready (q : Modulus) (m : Heap) : Prop extends Loaded q m where
  row : Built q 22 replaceRow.term m
  next : Built q 23 replaceCarry.term m

theorem ready (h : Stock q library m) : Ready q m :=
  ⟨loaded (fun b t e => h b t (List.mem_append_right _ e)),h _ _ (by simp [library]),
    h _ _ (by simp [library])⟩

theorem Ready.keep (k : Ready q m) (e : ∀ j : Bank, 10 ≤ j.val → u j=m j) : Ready q u :=
  ⟨k.toLoaded.keep e,k.row.keep (e _ (by decide)),k.next.keep (e _ (by decide))⟩

theorem Ready.one (k : Ready q m) (h : Only j m u) (hj : j.val < 10) : Ready q u :=
  k.keep fun i hi => h i (by intro hh; subst j; omega)

theorem Ready.run (k : Ready q m) (h : Run w s p r m u t) (e : top p < 10) : Ready q u :=
  k.keep fun _ hj => untouched h (e.trans_le hj)

theorem batches_top : top (clear ▷ batches) < 10 := by decide

end Fast.Vec
