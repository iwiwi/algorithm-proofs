module

public import Fast.Zone

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def answer : E := .read 1 0
def running : E := .read 6 0
def post : Code :=
  .store 6 0 (running+E.reg 35) ▷
  .store 1 0 (answer + (E.reg 39 - running)*E.reg 34) ▷
  .store 2 (.reg 32) (E.reg 35 + E.reg 34)

def posted (m : Heap) (i acc ans len : ℕ) :=
  wr (wr (wr m 6 0 acc) 1 0 ans) 2 i len

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i j b : ℕ} {xs ys : List ℕ}

theorem answerSmall {x : ℕ} (e : x ≤ a.N*a.N) : x < 2^a.w :=
  a.quadratic (by rw [mul_assoc]; omega)

theorem post_run (hi : i ≤ a.N)
    (ri : r 32=i) (ry : r 34=(bucket ys b i).length) (rx : r 35=(bucket xs b i).length)
    (rn : r 39=xs.length) (acc : m 6 0=(prior b xs i).length)
    (hx : xs.length ≤ a.N) (hn : (bucket (xs++ys) b i).length ≤ a.N)
    (ha : m 1 0 + between b xs ys i ≤ a.N*a.N) :
    Run a.w a.s post r m (posted m i (prior b xs (i+1)).length
      (m 1 0 + between b xs ys i) (bucket (xs++ys) b i).length) 40 := by
  rw [bucket_append,List.length_append] at hn ⊢
  let x := (bucket xs b i).length
  let y := (bucket ys b i).length
  let prefixSum := (prior b xs (i+1)).length
  have he : prefixSum=(prior b xs i).length+x := by unfold prefixSum; rw [prior_next,
    List.length_append]
  have hsum := (prior_le xs b (i+1)).trans hx
  have ep : Eval a.w a.s r m running (prior b xs i).length :=
    .load .zero (Fits.place (Nat.zero_le a.N)) acc (a.small ((prior_le _ _ _).trans hx))
  have ex (m : Heap) : Eval a.w a.s r m (.reg 35) x := .regEq rx (a.small (by unfold x; omega))
  have ey (m : Heap) : Eval a.w a.s r m (.reg 34) y := .regEq ry (a.small (by unfold y; omega))
  have e := (ep.add (ex m) (a.small (he ▸ hsum))).change he.symm
  let u := wr m 6 0 prefixSum
  have en : Eval a.w a.s r u (.reg 39) xs.length := .regEq rn (a.small hx)
  have es : Eval a.w a.s r u running prefixSum :=
    .load .zero (Fits.place (Nat.zero_le a.N)) (by simp [u]) (a.small hsum)
  have ea : Eval a.w a.s r u answer (m 1 0) :=
    .load .zero (Fits.place (Nat.zero_le a.N)) (by simp +decide [u]) (answerSmall (by omega))
  have ec : Eval a.w a.s r u ((E.reg 39-running)*E.reg 34) (between b xs ys i) := by
    rw [between,greater_eq]
    exact (en.sub es).mul (ey u) (a.prod (by omega) (by omega))
  have ez := ea.add ec (answerSmall ha)
  exact (Run.seq (Run.store .zero (Fits.place (Nat.zero_le a.N)) e)
    (.seq (.store .zero (Fits.place (Nat.zero_le a.N)) ez)
      (.store (.regEq ri (a.small hi)) (Fits.place hi)
        ((ex _).add (ey _) (a.small hn))))).more (by decide)

theorem posted_safe (base c k i x y l : ℕ) (t : Loaded q m) :
    Safe q m (posted m i x y l) base c k := by
  refine ⟨((t.written (b:=6) (by decide)).written (b:=1) (by decide)).written (by decide),
    ?_,?_,?_⟩
  · simp +decide [posted]
  · simp +decide [posted]
  intro j _
  simp +decide [posted]

/-- Specification of a complete iteration over a single destination digit. -/
structure Progress (q : Modulus) (m v : Heap) (base c k b i : ℕ) (xs ys : List ℕ) : Prop where
  safe : Safe q m v base c k
  buffer : v 5 = m 5
  sum : v 6 0 = (prior b xs (i+1)).length
  ans : v 1 0 = m 1 0 + between b xs ys i
  here : Child q v base c i (bucket (xs++ys) b i)
  there : ∀ j, i ≠ j → ∀ w : List ℕ, w.length ≤ c →
    Child q m base c j w → Child q v base c j w

theorem post_progress (z : Zone a base c k) (hi : i < k) (t : Loaded q m)
    (h : Moved q m u (loc base c i) (bucket (xs++ys) b i))
    (hl : (bucket (xs++ys) b i).length ≤ c) :
    Progress q m (posted u i (prior b xs (i+1)).length (u 1 0 + between b xs ys i)
      (bucket (xs++ys) b i).length) base c k b i xs ys := by
  have g := h.safe t z hi hl
  refine ⟨g.trans (posted_safe _ _ _ _ _ _ _ g.ready),?_,?_,?_,?_,?_⟩
  · simp +decide [posted,h.only 5 (by decide)]
  · simp +decide [posted]
  · simp +decide [posted,h.only 1 (by decide)]
  · simp +decide [Child,posted,h.holds]
  intro j hj w hw he
  obtain ⟨e1,e2⟩ := h.kept z hj hl he hw
  simp +decide [Child,posted,Ne.symm hj,e1,e2]

end Fast.Tab
