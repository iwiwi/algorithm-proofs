module

public import Fast.GSave

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

/-- For strict comparisons, reverse the order before assigning stable ranks. -/
def atPos (n : ℕ) (strict : Bool) (i : ℕ) := if strict then n-1-i else i
def atE (strict : Bool) : E := if strict then E.reg 0 - 1 - cur else cur

/-- Weak comparison when strict=false, strict comparison when strict=true. -/
abbrev passes (strict : Bool) (x y : ℕ) := x + strict.toNat ≤ y

structure Order (n r : ℕ) (x : Tape) (strict : Bool) (g : Tape) : Prop extends Listing n g where
  cross : ∀ i j, i < r → r ≤ j → j < n → (g i < g j ↔ passes strict (x i) (x j))

variable {n i j r : ℕ} {x g : Tape} {s : Bool} {m : Heap}

theorem atPos_lt (s : Bool) (hi : i < n) : atPos n s i < n := by
  unfold atPos; split <;> omega

theorem atPos_inv (s : Bool) (hi : i < n) : atPos n s (atPos n s i) = i := by
  unfold atPos; split <;> omega

theorem atE_eval (s : Bool) (hi : i < n) :
    Read n (source n i) m (atE s) (atPos n s i) := by
  have h : Read n (source n i) m cur i := ec (low hi.le)
  cases s
  · exact h
  exact ((en (source_zero _ _)).sub (cst (i:=1) (by decide))).sub h

theorem Rank.reversed (h : Rank n (x ∘ atPos n s) g) (r : ℕ) :
    Order n r x s (g ∘ atPos n s) := by
  refine ⟨⟨fun i hi => h.1.range _ (atPos_lt s hi),?_⟩,?_⟩
  · intro i hi j hj he
    have e := h.1.inj _ (atPos_lt s hi) _ (atPos_lt s hj) he
    rw [← atPos_inv s hi,← atPos_inv s hj,e]
  intro i j hi hj hl
  have hi' : i < n := by omega
  cases s
  · have hh : g i ≠ g j := fun e => (show i ≠ j by omega) (h.1.inj i hi' j hl e)
    have hc : g j < g i ↔ x j < x i := h.2 i j (by omega) hl
    simp [passes,atPos]
    omega
  have e : atPos n true j < atPos n true i := by simp [atPos]; omega
  have hc := h.2 _ _ e (atPos_lt true hi')
  simp only [Function.comp_apply,atPos_inv true hi',atPos_inv true hl] at hc
  exact hc

def fillRank (b : Bank) (s : Bool) : Code := .store 0 cur (high b (atE s))
def sort (b d : Bank) (s : Bool) :=
  call (fillRank b s) (Shift.restricted ranking) ▷ save d (.read 0 (atE s))

theorem atE_add (s : Bool) : (atE s).addShift := by
  cases s
  · exact True.intro
  exact ⟨⟨trivial,trivial⟩,trivial⟩

theorem sort_add (b d : Bank) (s : Bool) : (sort b d s).addShift :=
  ⟨call_add ⟨trivial,high_add (atE_add s) b⟩ (Shift.program_addShift _),
    save_add d (atE_add s)⟩

theorem fillRank_setup {b : Bank} (s : Bool) (h : Column n m b x) (hx : Bounded n x) :
    Setup n m (fillRank b s) id (x ∘ atPos n s) := by
  intro i hi u hu
  have e := atPos_lt s hi
  have eq := (hu b _ (Nat.le_add_right _ (atPos n s i))).trans (h _ e)
  have ev := fetch (source_zero _ _) (atE_eval s hi) e.le eq (Arith.grows _ (hx _ e))
  exact (Run.store (ec (low hi.le)) (low hi.le) ev).more (by cases s <;> simp [cur,high,base,atE,E.cost])

def fee (p : Code) := bill p + 34000
theorem pays (p : Code) (n : ℕ) :
    33000*(n+1)+charge n p+120*(n+1)+1 ≤ fee p * unitTime n := by
  rw [fee,Nat.add_mul,charge]
  have := covered n
  omega

theorem sort_run (b d : Bank) (s : Bool) (h : Column n m b x) (hx : Bounded n x) (r : ℕ)
    (hd0 : d ≠ 0) (hd10 : d.val < 10) :
    ∃ v g, Step n (sort b d s) (init n) m v (fee ranking * unitTime n) ∧
      Order n r x s g ∧ Column n v d g ∧ Outside n m v d.val := by
  have bound : Bounded n (x ∘ atPos n s) := fun _ hi => hx _ (atPos_lt _ hi)
  obtain ⟨v,hv,rv⟩ := rank_job bound
  have order := rv.reversed r
  have hd : Listing n id := ⟨fun _ h => h,fun _ _ _ _ e => e⟩
  obtain ⟨u,hu,eu,su⟩ := call_run (fillRank_setup s h hx) hd hv
  have hsave (i : ℕ) (hi : i < n) (z : Heap) (hz : Only d u z) (hn : d ≠ 0) :
      Read n (source n i) z (.read 0 (atE s)) ((v 0 ∘ atPos n s) i) := by
    have he := atPos_lt s hi
    exact (atE_eval s hi).load (low he.le)
      ((congrFun (hz 0 (Ne.symm hn)) _).trans (eu 0 _ (local_lt he.le)))
      (small (low (order.range _ hi).le))
  obtain ⟨z,hz,cz,oz⟩ := save_run _ (fun i hi z he => hsave i hi z he hd0)
    (by cases s <;> decide)
  exact ⟨z,_,(hu.seq hz).more (pays _ _),order,cz,Outside.after su oz le_rfl hd10⟩

end Fast.Geo
