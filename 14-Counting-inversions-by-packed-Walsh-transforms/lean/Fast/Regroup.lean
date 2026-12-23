module

public import Fast.Stage

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def placeRecord : Code :=
  append (4*(E.reg 33*E.reg 31)) (.reg 34) ((E.reg 32/E.reg 22)%E.reg 23) ▷
    .store 2 (.reg 33) (E.reg 34+1)
def bucketRecord : Code :=
  .bind 33 (E.reg 32/E.reg 31) (.bind 34 (.read 2 (.reg 33)) placeRecord)
def readRecord : Code :=
  .branch (less (.reg 27) (.reg 0)) (.bind 32 (.read 0 (.reg 27)) bucketRecord)
    (.bind 32 (.reg 27) bucketRecord)
def regroup : Code :=
  .bind 26 (.reg 24) <| .bind 28 0 <| .bind 31 (E.reg 22*E.reg 23) <|
  clear ▷ .repeat 27 (.reg 3) readRecord

structure Layout (a : Inv.Scale) (w B b d p : ℕ) (r : Tape) : Prop where
  mode : Mode a w B r
  grid : Grid a b d p
  width : d ≤ 2^w
  rb : r 22=b
  rd : r 23=d
  rs : r 31=b*d

structure Collected (q : Modulus) (w B : ℕ) (m u : Heap) (xs : List ℕ) (b d p : ℕ) : Prop where
  ready : Loaded q u
  input : u 0=m 0
  total : u 1=m 1
  lens : ∀ j, j < p → u 2 j = (row xs b d j).length
  words : Lines w B u xs b d p

def inserted (w B : ℕ) (u : Heap) (s j l v : ℕ) :=
  wr (spilled w B u (place j s) l v) 2 j (l+1)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {w B b d p i j x : ℕ} {xs ys : List ℕ}

theorem Layout.extend (g : Layout a w B b d p r) (j z : ℕ) (hj : 31 < j ∨ j=27) :
    Layout a w B b d p (put r j z) := by
  refine ⟨g.mode.set _ _ (by omega),g.grid,g.width,?_,?_,?_⟩ <;>
    simp only [put_ne (show 22≠j by omega),put_ne (show 23≠j by omega),
      put_ne (show 31≠j by omega),g.rb,g.rd,g.rs]

theorem Layout.digits (g : Layout a w B b d p r) (xs : List ℕ) (i : ℕ) :
    Digits (2^w) (row xs b d i) := fun _ h => (row_lt g.grid.dp h).trans_le g.width

theorem Layout.one (g : Layout a w B b d p r) (x : ℕ) :
    Digits (2^w) [x/b%d] :=
  .cons ((Nat.mod_lt _ g.grid.dp).trans_le g.width) (.nil _)

theorem placeRecord_run (g : Layout a w B b d p r)
    (hj : j < p) (hd : Digits (2^w) xs) (hl : xs.length ≤ b*d)
    (hc : Holds (2^w) B (u 3) (place j (b*d)) xs)
    (hx : x < a.N) (rx : r 32=x) (rj : r 33=j) (rl : r 34=xs.length) :
    Run a.w a.s placeRecord r u (inserted w B u (b*d) j xs.length (x/b%d)) 90 := by
  have h := g.grid
  have ej (u : Heap) : Eval a.w a.s r u (.reg 33) j := .regEq rj (a.small (hj.le.trans h.pn))
  have es : Eval a.w a.s r u (.reg 31) (b*d) := .regEq g.rs (a.small h.size)
  have ep := evalPlace _ _ (ej u) es ((Nat.mul_le_mul_right _ hj.le).trans h.cover.le)
  have el : Eval a.w a.s (put r 45 (place j (b*d))) u (.reg 34) xs.length :=
    .regEq (by simp +decide [rl]) (a.small (hl.trans h.size))
  have hv : Eval a.w a.s (put (put r 45 (place j (b*d))) 46 xs.length) u
      ((E.reg 32 / E.reg 22) % E.reg 23) (x/b%d) :=
    ((Eval.regEq (by simp +decide [rx]) (a.small hx.le)).div
      (.regEq (by simp +decide [g.rb]) (a.small h.bn)) h.bp).rem
      (.regEq (by simp +decide [g.rd]) (a.small h.dn)) h.dp
  have he : enc w [x/b%d] = x/b%d := by simp [enc,pack]
  have hm : place j (b*d)+b*d+1<a.s := by simpa [loc] using h.zone.room hj
  have h1 := append_run (t:=80) g.mode hc hd (g.one x) g.mode.bp
    (by omega) ep el (hv.change he.symm) (by decide)
  rw [he] at h1
  have hw : xs.length+1 < 2^a.w := a.linear (by have := h.size; have := a.npos; omega)
  exact (Run.seq h1 (.store (ej _) (Fits.place (hj.le.trans h.pn))
    ((Eval.regEq rl el.word).add (.one (q:=a)) hw))).more (by decide)

theorem Collected.insert (h : Collected q w B m u xs b d p) (g : Layout a w B b d p r)
    (hx : x < a.N) (len : ∀ j, j < p → (row xs b d j).length ≤ b*d) :
    Collected q w B m (inserted w B u (b*d) (x/(b*d)) (row xs b d (x/(b*d))).length (x/b%d))
      (xs ++ [x]) b d p := by
  let j := x/(b*d)
  have hj := g.grid.index hx
  have he : enc w [x/b%d] = x/b%d := by simp [enc,pack]
  have ho := spilled_only w B u (place j (b*d)) (row xs b d j).length (x/b%d)
  refine ⟨(h.ready.one ho (by decide)).written (by decide),?_,?_,?_,?_⟩
  · simp +decide [inserted,spilled,h.input]
  · simp +decide [inserted,spilled,h.total]
  · intro i hi
    rw [row_append]
    by_cases eq : i = x/(b*d)
    · subst i; simp +decide [inserted,row_eq]
    have hn := Ne.symm eq
    simp +decide [inserted,spilled,row_eq,eq,hn,h.lens i hi]
  intro i hi
  rw [row_append]
  by_cases eq : i=x/(b*d)
  · subst i
    have hr : row [x] b d (x/(b*d))=[x/b%d] := by simp [row_eq]
    rw [hr,inserted,wr_other (by decide)]
    have e := spilled_holds (h.words _ hj) g.mode.bp (g.digits _ _) (g.one x) g.mode.bp
    rwa [he] at e
  have hr : row [x] b d i=[] := by simp [row_eq,Ne.symm eq]
  rw [hr,List.append_nil,inserted,wr_other (by decide)]
  apply (h.words i hi).congr g.mode.bp
  intro k hk
  apply spilled_out
  simpa [loc] using g.grid.zone.disjoint (Ne.symm eq) (len _ hj) (hk.trans (len _ hi))

end Fast.Tab
