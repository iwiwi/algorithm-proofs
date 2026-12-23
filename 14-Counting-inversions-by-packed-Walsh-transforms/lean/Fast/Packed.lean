module

public import Fast.Lanes

@[expose] public section
namespace Fast.Tab
open Mat

abbrev Array (q : Slice) := Fin q.s → ℕ

namespace Modulus
variable (q : Modulus)

def inBound (x : Array q.toSlice) := ∀ i k, q.lane (x i) k < q.p

def vector (x : Array q.toSlice) (k : Fin q.lanes) (i : Fin q.s) : ZMod q.p :=
  q.lane (x i) k

/-- The pointwise meaning of running the selected circuit on packed data. -/
def computed (x y : Array q.toSlice) :=
  ∀ i k, q.lane (y i) k = (act (raw (ZMod q.p) q.h) (q.vector x k) i).val

def networkOK (x : Array q.toSlice) (w : ℕ → ℕ) (g : ℕ) :=
  w 0 = 0 ∧ (∀ i : Fin q.s, w (i.val+1) = x i) ∧
    ∀ i : Fin g, w (q.s+1+i.val) =
      q.combine (q.atSlot q.program 2 i.val) (q.atSlot q.program 3 i.val)
        (w (q.atSlot q.program 0 i.val)) (w (q.atSlot q.program 1 i.val))

def readout (w : ℕ → ℕ) (i : Fin q.s) := w (q.atSlot q.program 4 i.val)

variable {q} {x y u : Array q.toSlice} {w : ℕ → ℕ}

theorem actual (h : q.networkOK x w q.gates) (hx : q.inBound x) : q.computed x (q.readout w) := by
  intro j k
  obtain ⟨a,ha⟩ := q.original (q.vector x k)
  obtain ⟨b,hz,hi,hg,ho⟩ := q.accepted.2 a
  have e (i : ℕ) (hl : i < q.slots q.gates) : q.lane (w i) k = q.wire b.val i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases h0 : i=0
      · rw [h0,h.1,hz]; simp [Slice.lane,get]
      by_cases h1 : i ≤ q.s
      · let l : Fin q.s := ⟨i-1,by omega⟩
        rw [show i=l.val+1 by dsimp [l]; omega,h.2.1 l,hi l]
        have he := congrArg ZMod.val (congrFun ha l)
        simp only [input,vector,ZMod.val_natCast,
          Nat.mod_eq_of_lt (show q.inputAt a.val l.val < q.p from Nat.mod_lt _ q.pp),
          Nat.mod_eq_of_lt (hx l k)] at he
        exact he.symm
      unfold Slice.slots at hl
      let t : Fin q.gates := ⟨i-(q.s+1),by omega⟩
      have el : i=q.s+1+t.val := by dsimp [t]; omega
      obtain ⟨e1,e2⟩ := q.accepted.1.1 t
      have e3 := e1.trans_eq el.symm
      have e4 := e2.trans_eq el.symm
      rw [el,h.2.2 t,hg t,q.lane_combine,
        ih _ e3 (e3.trans hl),ih _ e4 (e4.trans hl)]
  rw [readout,e _ (q.accepted.1.2 j),ho j,resultAt_eq,ha]

theorem bounded (h : q.computed x y) : q.inBound y := by
  intro i k
  rw [h i k]; exact ZMod.val_lt _

theorem vec_act (h : q.computed x y) (k : Fin q.lanes) :
    q.vector y k = act (raw (ZMod q.p) q.h) (q.vector x k) := by
  funext i
  rw [vector,h,ZMod.natCast_zmod_val]

def phaseAll (q : Modulus) (x : Array q.toSlice) (i : Fin q.s) := q.phase i.val (x i)
def spreadAll (q : Modulus) (x : Array q.toSlice) (i : Fin q.s) := q.spread (x i)
def shrinkAll (q : Modulus) (x : Array q.toSlice) (i : Fin q.s) := q.shrink (x i)
def turnAll (q : Modulus) (x : Array q.toSlice) (i : Fin q.s) := q.turn i.val (x i)

theorem spread_bound (q : Modulus) (x : Array q.toSlice) : q.inBound (q.spreadAll x) := by
  intro i k
  rw [spreadAll,q.lane_spread]
  exact (q.plain_lt _ _).trans q.large

theorem phase_bound (q : Modulus) (x : Array q.toSlice) : q.inBound (q.phaseAll x) := by
  intro i k
  rw [phaseAll,q.lane_phase]
  exact Nat.mod_lt _ q.pp

theorem two_pass (hy : q.computed (q.spreadAll x) y) (hu : q.computed (q.phaseAll y) u)
    (i : Fin q.s) (k : Fin q.lanes) :
    q.plain (q.shrinkAll u i) k = q.plain (x (perm i (q.column k))) k := by
  let t := q.vector (q.spreadAll x) k
  have e (j : Fin q.s) : q.vector (q.phaseAll y) k j =
      (q.normal : ZMod q.p) * ((sign q.h q.p (q.column k).val j.val : ZMod q.p) *
        act (raw (ZMod q.p) q.h) t j) := by
    rw [vector,phaseAll,q.phase_cast]
    exact congrArg (fun z => (q.normal:ZMod q.p)*((sign q.h q.p (q.column k).val j.val:ZMod q.p)*z)) (congrFun (vec_act hy k) j)
  have he : q.vector u k i = t (perm i (q.column k)) := by
    rw [vec_act hu k]
    have ea := raw_shift q.prime (q.column k) t i
    have hb : act (raw (ZMod q.p) q.h) (q.vector (q.phaseAll y) k) i =
        (q.normal:ZMod q.p) * act (raw (ZMod q.p) q.h)
        (fun j => (sign q.h q.p (q.column k).val j.val:ZMod q.p) * act (raw (ZMod q.p) q.h) t j) i := by
      rw [funext e,act,act,Finset.mul_sum]
      apply Fintype.sum_congr
      intro j; exact mul_left_comm _ _ _
    rw [hb,ea,← mul_assoc,q.normalized,one_mul]
  have hl := congrArg ZMod.val he
  simp only [t,vector,ZMod.val_natCast,Nat.mod_eq_of_lt (bounded hu i k),
    Nat.mod_eq_of_lt ((q.plain_lt (x (perm i (q.column k))) k).trans q.large),spreadAll,q.lane_spread] at hl
  rw [shrinkAll,q.plain_shrink,hl,Nat.mod_eq_of_lt (q.plain_lt _ _)]

/-- Row j receives block j from every original row in order. -/
def transposed (q : Modulus) (x y : Array q.toSlice) :=
  ∀ i j : Fin q.s, get q.block (y i) j.val = get q.block (x j) i.val

theorem transpose (hy : q.computed (q.spreadAll (q.turnAll x)) y)
    (hu : q.computed (q.phaseAll y) u) : q.transposed x (q.turnAll (q.shrinkAll u)) := by
  intro i j
  have h (z : ℕ) (r : Fin q.s) : get q.block z r.val < 2^(q.span*q.h) := by
    rw [← q.block_eq]; exact get_lt _ _ _
  rw [turnAll,q.turn_get]
  change get q.block (q.shrinkAll u i) (perm i j).val = _
  apply word_eq (h _ _) (h _ _)
  intro k
  rw [q.plain_field, two_pass hy hu i _,q.column_index,perm_twice,← q.plain_field,
    turnAll,q.turn_get]
  change get q.h (get q.block (x j) (perm j (perm i j)).val) k.val = _
  rw [perm_comm i j,perm_twice]

end Modulus
end Fast.Tab
