module

public import Inv.Layout

@[expose] public section
namespace Inv.RAM
open E

/-- Reset only the lengths and the first packet of each group. -/
def clearCode : Code :=
  .repeat 13 (reg 11) (.store 3 (4*(reg 13*reg 12)) 0 ▷ .store 2 (reg 13) 0)

/-- Insert the element in register 14, given its group and the current length. -/
def insertCode : Code :=
  appendCode (4*(reg 15*reg 12)) (reg 16) ((reg 14 / reg 8) % reg 10) ▷
    .store 2 (reg 15) (reg 16 + 1)

def routeCode : Code :=
  .bind 15 (reg 14 / reg 12) (.bind 16 (read 2 (reg 15)) insertCode)

def fetchCode : Code :=
  .branch (less (reg 13) (reg 0)) (.bind 14 (read 0 (reg 13)) routeCode)
    (.bind 14 (reg 13) routeCode)

def groupCode : Code := clearCode ▷ .repeat 13 (reg 3) fetchCode

structure Groups (q : Scale) (b a p : Nat) (r : Tape) : Prop extends Config q r where
  rb : r 8 = b
  ra : r 10 = a
  rp : r 11 = p
  rs : r 12 = b*a

variable {q : Scale} {r : Tape} {m u : Heap} {b a p k x : Nat} {xs : List Nat}

theorem Groups.extendAt (h : Groups q b a p r) (i x : Nat) (hi : 12 < i) :
    Groups q b a p (put r i x) :=
  ⟨h.toConfig.extend i x (by omega), (put_ne (by omega)).trans h.rb,
   (put_ne (by omega)).trans h.ra, (put_ne (by omega)).trans h.rp,
   (put_ne (by omega)).trans h.rs⟩

/-- Invariant for the prefix of the scan already processed. -/
structure Grouped (q : Scale) (m u : Heap) (xs : List Nat) (b a p : Nat) : Prop where
  stable : Stable q m u
  total : u 1 = m 1
  lengths : ∀ j, j < p → u 2 j = (row xs b a j).length
  words : Rows q u xs b a p

private def Cleared (q : Scale) (m u : Heap) (s k : Nat) : Prop :=
  Stable q m u ∧ u 1 = m 1 ∧ ∀ i, i < k → u 2 i = 0 ∧ u 3 (place i s) = 0

theorem runClear (cfg : Groups q b a p r) (lay : Level q b a p) (ht : Table q m) :
    ∃ u, Run q.w q.s clearCode r m u (3+14*p) ∧ Grouped q m u [] b a p := by
  have hp : Eval q.w q.s r m (reg 11) p := .regEq cfg.rp (q.small lay.pn)
  have h0 : Cleared q m m (b*a) 0 := ⟨⟨rfl,ht⟩,rfl,by simp⟩
  have step (i : Nat) (hi : i < p) (v : Heap) (hv : Cleared q m v (b*a) i) :
      ∃ z, Run q.w q.s (.store 3 (4*(reg 13*reg 12)) 0 ▷ .store 2 (reg 13) 0)
        (put r 13 i) v z 12 ∧ Cleared q m z (b*a) (i+1) := by
    have he : i < q.s := by have := lay.pn; unfold Scale.s; omega
    have hj : place i (b*a) < q.s := by have := lay.room hi; omega
    have ei (z : Heap) : Eval q.w q.s (put r 13 i) z (reg 13) i := .regEq put_eq (q.addr he)
    have es : Eval q.w q.s (put r 13 i) v (reg 12) (b*a) :=
      .regEq (by simp [cfg.rs]) (q.small lay.size)
    refine ⟨_, (Run.seq (.store (placeEval lay hi (ei v) es) hj .zero)
        (.store (ei _) he .zero)).more (by decide), ?_⟩
    rcases hv with ⟨st,tot,h⟩
    refine ⟨⟨by simp +decide [st.input],
      (st.table.store_kept (by decide)).store_kept (by decide)⟩, by simp +decide [tot], ?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j; simp +decide
    · obtain ⟨e1,e2⟩ := h j (by omega)
      have hne : place j (b*a) ≠ place i (b*a) := by
        have := place_later (show j < i by omega) (b*a)
        have := lay.sp
        omega
      simp +decide [eq,hne,e1,e2]
  obtain ⟨u,run,st,tot,hd⟩ := Run.loopState (i := 13) (fun k v => Cleared q m v (b*a) k)
    12 (t := 3+14*p) hp h0 step (by simp only [E.cost]; omega)
  refine ⟨u,run,st,tot,?_,?_⟩
  · intro j hj
    exact (hd j hj).1
  intro j hj
  exact Holds.empty q.lpos (hd j hj).2

def inserted (q : Scale) (u : Heap) (s j l v : Nat) :=
  wr (pushed q u (place j s) l v) 2 j (l+1)

theorem runInsert {j : Nat} (cfg : Groups q b a p r) (lay : Level q b a p)
    (hj : j < p) (hd : Digits q.R xs) (hl : xs.length ≤ b*a)
    (hc : Holds q.R q.L (u 3) (place j (b*a)) xs)
    (hx : x < q.N) (rx : r 14 = x) (rj : r 15 = j) (rl : r 16 = xs.length) :
    Run q.w q.s insertCode r u
      (inserted q u (b*a) j xs.length (x/b%a)) 66 := by
  have ej (u : Heap) : Eval q.w q.s r u (reg 15) j :=
    .regEq rj (q.small (Nat.le_trans (Nat.le_of_lt hj) lay.pn))
  have es : Eval q.w q.s r u (reg 12) (b*a) := .regEq cfg.rs (q.small lay.size)
  have ep := placeEval lay hj (ej u) es
  have el : Eval q.w q.s (put r 20 (place j (b*a))) u (reg 16) xs.length :=
    .regEq (by simp [rl]) (q.small (Nat.le_trans hl lay.size))
  have hv : Eval q.w q.s (put (put r 20 (place j (b*a))) 21 xs.length) u
      ((reg 14 / reg 8) % reg 10) (x/b%a) :=
    ((Eval.regEq (by simp [rx]) (q.small (Nat.le_of_lt hx))).div
      (.regEq (by simp [cfg.rb]) (q.small lay.bn)) lay.bp).rem
      (.regEq (by simp [cfg.ra]) (q.small (Nat.le_trans lay.digit q.rn))) lay.ap
  have hz : Digits q.R [x/b%a] :=
    .cons (Nat.lt_of_lt_of_le (Nat.mod_lt _ lay.ap) lay.digit) (.nil _)
  have he : pack q.R [x/b%a] = x/b%a := by simp [pack]
  have h1 := runAppend (t := 56) cfg.toConfig hc hd hz q.lpos
    (by have := lay.room hj; omega) ep el (hv.change he.symm) (by decide)
  rw [he] at h1
  have hj' : j < q.s := by have := lay.pn; unfold Scale.s; omega
  have hw : xs.length+1 < 2^q.w := q.linear (by have := lay.size; have := q.npos; omega)
  exact (Run.seq h1 (.store (ej _) hj' ((Eval.regEq rl el.word).add (.one (q := q)) hw))).more
    (by decide)

theorem Grouped.insert (h : Grouped q m u xs b a p) (lay : Level q b a p)
    (hx : x < q.N) (len : ∀ j, j < p → (row xs b a j).length ≤ b*a) :
    Grouped q m (inserted q u (b*a) (x/(b*a)) (row xs b a (x/(b*a))).length (x/b%a))
      (xs ++ [x]) b a p := by
  let j := x/(b*a)
  have hj := lay.parent hx
  have hz : Digits q.R [x/b%a] :=
    .cons (Nat.lt_of_lt_of_le (Nat.mod_lt _ lay.ap) lay.digit) (.nil _)
  have he : pack q.R [x/b%a] = x/b%a := by simp [pack]
  refine ⟨⟨by simp +decide [inserted,h.stable.input],
    h.stable.table.pushed_kept.store_kept (by decide)⟩,
    by simp +decide [inserted,h.total],?_,?_⟩
  · intro i hi
    rw [row_append]
    by_cases eq : i = x/(b*a)
    · subst i
      simp +decide [inserted, row_eq]
    · have hn := Ne.symm eq
      simp +decide [inserted, row_eq, eq, hn, h.lengths i hi]
  intro i hi
  rw [row_append]
  by_cases eq : i = x/(b*a)
  · subst i
    have hr : row [x] b a (x/(b*a)) = [x/b%a] := by simp [row_eq]
    rw [hr, inserted, wr_other (by decide)]
    have g := pushed_holds (h.words _ hj) (lay.digits _ _) hz q.lpos
    rwa [he] at g
  · have hr : row [x] b a i = [] := by simp [row_eq, Ne.symm eq]
    rw [hr, List.append_nil, inserted, wr_other (by decide)]
    apply (h.words i hi).congr q.lpos
    intro k hk
    apply pushed_away
    have hi' := len i hi
    have hj' := len _ hj
    have := lay.sp
    rcases Nat.lt_or_gt_of_ne eq with hlt|hlt
    · have := place_later hlt (b*a)
      omega
    · have := place_later hlt (b*a)
      omega

end Inv.RAM
