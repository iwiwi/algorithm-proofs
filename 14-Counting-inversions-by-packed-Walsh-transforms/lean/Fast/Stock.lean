module

public import Fast.Pass
public import Fast.Inside

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def books : Library :=
  [(15,splitRow.term),(16,glueRow.term),(17,tags.term),(18,middle.term),
   (19,freq.term),(20,offset.term),(21,localCount.term)] ++ core

set_option maxRecDepth 4096 in
theorem books_good : good books := by
  simp only [books,core,List.cons_append,List.nil_append,good,includes,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil]
  repeat' first | apply And.intro | decide

structure Loaded (q : Modulus) (m : Heap) : Prop extends StockCore q m where
  cut : Built q 15 splitRow.term m
  glue : Built q 16 glueRow.term m
  tags : Built q 17 Tab.tags.term m
  mid : Built q 18 middle.term m
  freq : Built q 19 Tab.freq.term m
  offset : Built q 20 Tab.offset.term m
  localCount : Built q 21 Tab.localCount.term m

variable {q : Modulus} {m u : Heap} {b : Bank}

theorem loaded (h : Stock q books m) : Loaded q m := by
  refine ⟨core_ready (fun b t e => h b t (List.mem_append_right _ e)),?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply h <;> simp [books]

theorem Loaded.keep (k : Loaded q m) (e : ∀ b : Bank, 10 ≤ b.val → u b = m b) :
    Loaded q u :=
  ⟨⟨k.linear.keep (e _ (by decide)),k.phase.keep (e _ (by decide)),k.turn.keep (e _ (by decide)),
    k.spread.keep (e _ (by decide)),k.shrink.keep (e _ (by decide))⟩,
    k.cut.keep (e _ (by decide)),k.glue.keep (e _ (by decide)),k.tags.keep (e _ (by decide)),
    k.mid.keep (e _ (by decide)),k.freq.keep (e _ (by decide)),k.offset.keep (e _ (by decide)),
    k.localCount.keep (e _ (by decide))⟩

theorem Loaded.one (k : Loaded q m) (h : Only b m u) (hb : b.val < 10) : Loaded q u :=
  k.keep fun j e => h j (by intro r; subst b; omega)

theorem Loaded.written (k : Loaded q m) (hb : b.val < 10) {x y : ℕ} : Loaded q (wr m b x y) :=
  k.one (Only.wrote _ _ _ _) hb

theorem Loaded.work (k : Loaded q m) (h : Work m u) : Loaded q u :=
  k.keep fun j e => h j (by intro r; subst j; exact (by decide : ¬10 ≤ (5 : Bank).val) e)
    (by intro r; subst j; exact (by decide : ¬10 ≤ (7 : Bank).val) e)

/-- All permanently assigned registers for routing and counting. -/
structure Setup (a : Inv.Scale) (q : Modulus) (r : Tape) : Prop extends CircuitRegs q r where
  k : r 1 = a.K
  n : r 3 = a.N
  width : r 13 = q.B
  batch : r 14 = q.M
  piece : r 15 = q.a
  length : r 16 = q.L
  wide : r 17 = q.W
  radixL : r 18 = q.R

variable {a : Inv.Scale} {r : Tape}

theorem Setup.extend (h : Setup a q r) (i x : ℕ) (hi : 21 < i) :
    Setup a q (put r i x) := by
  refine ⟨h.toCircuitRegs.extend i x hi,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [put_ne (show 1≠i by omega),put_ne (show 3≠i by omega),
      put_ne (show 13≠i by omega),put_ne (show 14≠i by omega),put_ne (show 15≠i by omega),
      put_ne (show 16≠i by omega),put_ne (show 17≠i by omega),put_ne (show 18≠i by omega),
      h.k,h.n,h.width,h.batch,h.piece,h.length,h.wide,h.radixL]

theorem Slice.Bm (q : Slice) : q.B ≤ q.M := Nat.le_mul_of_pos_left _ q.sp

theorem Setup.eb (f : Setup a q r) (h : Fits a q) : Eval a.w a.s r m (.reg 13) q.B :=
  .regEq f.width (h.small (q.elt_lt q.Bm).le)

theorem Setup.em (f : Setup a q r) (h : Fits a q) : Eval a.w a.s r m (.reg 14) q.M :=
  .regEq f.batch (h.small (q.elt_lt (le_refl _)).le)

theorem Setup.eh (f : Setup a q r) (h : Fits a q) : Eval a.w a.s r m (.reg 6) q.h :=
  .regEq f.rh (h.small (q.hs.trans q.s_lt).le)

theorem Setup.el (f : Setup a q r) (h : Fits a q) : Eval a.w a.s r m (.reg 16) q.L :=
  .regEq f.length (h.small (q.word_lt (by have := q.L_le_W; omega)).le)

theorem Setup.ew (f : Setup a q r) (h : Fits a q) : Eval a.w a.s r m (.reg 17) q.W :=
  .regEq f.wide (h.small (q.word_lt (by omega)).le)

theorem Setup.er (f : Setup a q r) (h : Fits a q) : Eval a.w a.s r m (.reg 18) q.R :=
  .regEq f.radixL (h.small q.R_lt.le)

theorem Setup.en (f : Setup a q r) : Eval a.w a.s r m (.reg 3) a.N :=
  .regEq f.n (a.small (le_refl _))

theorem Setup.ek (f : Setup a q r) : Eval a.w a.s r m (.reg 1) a.K :=
  .regEq f.k (a.small a.kn.le)

end Fast.Tab
