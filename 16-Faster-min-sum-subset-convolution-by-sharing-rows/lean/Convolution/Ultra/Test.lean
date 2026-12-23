module

public import Convolution.Ultra.Equation

@[expose] public section
set_option autoImplicit false

/-! Guess the difference to the first item from a residue modulo
three. Acceptance by the selected checks implies every equality.
If a guess fails, at least one item is permanently discarded. -/

namespace MSSC.Ultra

open Heavy

def guess (q : Digit) (b a : Item) := (q.val a - q.val b + 1) % 3 - 1
def line (q : Digit) (l : List Item) : List Eqn :=
  l.map fun a => (a,l.headD blank,guess q (l.headD blank) a)

def rows (q : Digit) (r : Rows) := (cube q.n).flatMap fun s => line q (r s)
def chosen (q : Digit) (r : Rows) := Pivot.keep (count q.n) (form q.n) (rows q r)
def flags (q : Digit) (r : Rows) := (chosen q r).map fun e =>
  decide (q.val e.1 - q.val e.2.1 = e.2.2)
def test (q : Digit) (r : Rows) := ((flags q r).filter (!·)).isEmpty
def exactRows (q : Digit) (r : Rows) := ∀ s ∈ cube q.n, ∀ a ∈ r s,
  q.val a - q.val ((r s).headD blank) = guess q ((r s).headD blank) a

variable {n : Nat} {q : Digit} {r : Rows} {s : Mask} {e : Eqn}

theorem guess_le (q : Digit) (b a : Item) : (guess q b a).natAbs ≤ 1 := by
  unfold guess; omega

theorem head_ok (h : Full n r) (hs : s ∈ cube n) : (r s).headD blank ∈ r s :=
  Heavy.head_in (h _ hs).1

theorem rows_length (q : Digit) (r : Rows) : (rows q r).length = volume q.n r := by
  simp only [rows,length_bind,line,List.length_map,volume]

theorem rows_ok (h : Full q.n r) (he : e ∈ rows q r) : valid q.n e := by
  obtain ⟨s,hs,hg⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact ⟨s,hs,(h _ hs).2 _ ha,(h _ hs).2 _ (head_ok h hs),guess_le ..⟩

theorem short_rows (h : Full q.n r) :
    Pivot.SmallRows (count q.n) (form q.n) (rows q r) :=
  fun _ he => form_bound (rows_ok h he)

theorem chosen_le (h : Full q.n r) : (chosen q r).length ≤ count q.n :=
  Pivot.short (short_rows h)

theorem chosen_ok (h : Full q.n r) (he : e ∈ chosen q r) : valid q.n e :=
  rows_ok h ((Pivot.selector (short_rows h)).sub he)

theorem passes_iff : test q r = true ↔ ∀ e ∈ chosen q r, check q e := by
  simp [test,flags,List.filter_eq_nil_iff,check]

theorem recovered (h : Full q.n r) (ht : test q r = true) : exactRows q r := by
  have hz : Pivot.Pass (count q.n) (form q.n) (values q) (chosen q r) :=
    fun e he => (form_value (chosen_ok h he)).mpr (passes_iff.mp ht e he)
  have hall := Pivot.tests (short_rows h) hz
  intro s hs a ha
  let u : Eqn := (a,(r s).headD blank,guess q ((r s).headD blank) a)
  have hu : u ∈ rows q r := List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  exact (form_value (rows_ok h hu)).mp (hall u hu)

theorem no_loss (h : Full q.n r) (hc : q.discard r = 0) : exactRows q r := by
  have ok (s : Mask) (hs : s ∈ cube q.n) (a : Item) (ha : a ∈ r s) :
      q.val a = q.best r s ∨ q.val a = q.best r s + 1 := by
    have h₁ : losses (r s) q.val (q.best r s) ≤ q.discard r :=
      mass_mem_le hs (fun t => losses (r t) q.val (q.best r t))
    have h₂ : hit (good (q.best r s) (q.val a) = false) ≤ losses (r s) q.val (q.best r s) :=
      mass_mem_le ha (fun u => hit (good (q.best r s) (q.val u) = false))
    apply good_iff.mp
    cases h₃ : good (q.best r s) (q.val a) with
    | true => rfl
    | false => simp [hit,h₃] at h₂; omega
  intro s hs a ha
  have := ok s hs a ha
  have := ok s hs _ (head_ok h hs)
  unfold guess
  omega

theorem failure (h : Full q.n r) (ht : test q r = false) : 1 ≤ q.discard r := by
  by_cases e : q.discard r = 0
  · have hx := no_loss h e
    have ha : test q r = true := by
      apply passes_iff.mpr
      intro z hz
      obtain ⟨s,hs,hg⟩ := List.mem_flatMap.mp ((Pivot.selector (short_rows h)).sub hz)
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      exact hx s hs a ha
    rw [ha] at ht
    contradiction
  · omega

end MSSC.Ultra
