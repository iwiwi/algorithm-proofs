module

public import Interval.OuterStep

@[expose] public section

namespace Interval.OrderedKeys

variable {τ : Domain}

def empty (p : Params) : Result (Core τ) :=
  let v := Fast.start (native p) []
  ⟨⟨.empty,.nil,v.state,1⟩,v.answer,v.work+1,v.peak+1⟩

/-- Opening by repeated insertion avoids a comparison sorting primitive.
The direct comparison variant in the report has a faster opening. -/
def openPool (p : Params) : (Pool τ.T) → Result (Core τ)
  | [] => empty p
  | i :: is =>
    let prev := openPool p is
    merge prev (finishStep p prev.state (.put i))

/-- Enumeration reads the active native bags. The keys recover the original
jobs from the outer slots, even across the native epoch changes. -/
def reset (p : Params) (s : Core τ) : Result (Core τ) :=
  let live := (Fast.members s.inner.frames).filterMap (original (bits p) s.slots)
  let rebuilt := openPool p live
  let list := 1 + s.inner.frames.length + live.length
  {rebuilt with work := list + rebuilt.work, peak := list + rebuilt.peak}

variable {p : Params} {count cash : Nat} {xs : Pool τ.T} {s : Core τ}

theorem empty_space (p : Params) : 1 + (Tree.empty (τ := τ)).credit ≤ 1 + rate p * 0 := by
  rw [Nat.mul_zero]
  exact Nat.le_refl _

theorem empty_cash (p : Params) (c : Nat) : c = c + tokenBill p * (Tree.empty (τ := τ)).credit := by
  rw [Tree.credit, Nat.mul_zero, Nat.add_zero]

theorem empty_hold (p : Params) (s : Fast.Store) (c : Nat)
    (inv : Fast.Invariant (native p) [] s c) :
    Holds p 0 ([] : Pool τ.T) ⟨.empty, .nil, s, 1⟩ c := by
  have emb : Embeds (Tree.empty (τ := τ)) (bits p) [] :=
    ⟨.nil, Nat.zero_le _, by simp [Covers]⟩
  have hx : Fast.Invariant (native p) (encode (Tree.empty (τ := τ)) (bits p) []) s c := by
    rw [encode, List.map_nil]; exact inv
  exact ⟨by simp [Valid], True.intro, Nat.zero_le _, emb, Tracks.nil (native p),
    empty_space (τ := τ) p, c, hx, empty_cash (τ := τ) p c⟩

theorem empty_cost (p : Params) {x c : Nat}
    (pay : x + c ≤ 2048 * Fast.scale (native p).w 0) :
    x + 1 + c ≤ income p := by
  have rate := (cost_rates p).2.2.1
  have le : (native p).w+1 ≤ ((native p).w+1)^2 := by
    simpa using Nat.pow_le_pow_right (n := (native p).w+1) (Nat.succ_pos _)
      (show 1 ≤ 2 by decide)
  simp [Fast.scale] at pay
  unfold budget Fast.budget at rate
  omega

theorem open_empty (p : Params) :
    let r := empty (τ := τ) p
    MaximumPacking ([] : Pool τ.T) r.answer ∧ r.peak ≤ capacity p ∧
    ∃ c, Holds p 0 [] r.state c ∧ r.work + c ≤ income p := by
  have v : Valid (native p).n ([] : Pool) := by simp [Valid]
  have b : Bounded (native p) [] := by simp [Bounded]
  obtain ⟨ans, pk, c, inv, pay⟩ := Fast.start_ok v b
  have cap := resident (p := p) (count := 0) (used := 1) (Nat.zero_le _) (by simp)
  change _ ≤ peak (native p) at pk
  refine ⟨(empty_hold (τ := τ) p _ _ inv).codes.optimal ans, ?_, c, empty_hold p _ _ inv, empty_cost p pay⟩
  change (Fast.start (native p) []).peak + 1 ≤ _
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_left pk _) cap

theorem valid_tail {i : Job τ.T} (v : Valid p.n (i :: xs)) :
    Valid p.n xs ∧ Legal p.n xs (.put i) := by
  obtain ⟨nd, len, bound⟩ := v
  rw [List.map_cons, List.nodup_cons] at nd
  rw [List.length_cons] at len
  exact ⟨⟨nd.2, by omega, fun j m => bound j (List.mem_cons_of_mem _ m)⟩,
    bound i (by simp), nd.1, len⟩

theorem openPool_ok (v : Valid p.n xs) :
    let r := openPool p xs
    MaximumPacking xs r.answer ∧ r.peak ≤ capacity p ∧
    ∃ c, Holds p xs.length xs r.state c ∧ r.work + c ≤ income p * (1+xs.length) := by
  induction xs with
  | nil =>
    simp only [openPool, List.length_nil, Nat.add_zero, Nat.mul_one]
    exact open_empty p
  | cons i is ih =>
    obtain ⟨tail, fresh⟩ := valid_tail (p := p) v
    obtain ⟨_, pk, c, h, bill⟩ := ih tail
    have size := v.2.1
    rw [List.length_cons] at size
    obtain ⟨ans, peak, c', next, pay⟩ := h.put fresh (by omega)
    refine ⟨ans, Nat.max_le.mpr ⟨pk,peak⟩, c', next, ?_⟩
    rw [openPool]
    simp only [merge, List.length_cons, ← Nat.add_assoc]
    rw [Nat.mul_succ]
    omega

theorem reset_ok (h : Holds p count xs s cash) :
    let r := reset p s
    MaximumPacking xs r.answer ∧ r.peak ≤ 2*capacity p ∧
    ∃ c, Holds p xs.length xs r.state c ∧ r.work + c ≤ 2*income p*(1+xs.length) := by
  have pm := h.recover
  have v := h.live
  have val : Valid p.n ((Fast.members s.inner.frames).filterMap (original (bits p) s.slots)) :=
    ⟨(pm.symm.map _).nodup v.1, by rw [pm.length_eq]; exact v.2.1,
      fun i m => v.2.2 i (pm.subset m)⟩
  obtain ⟨ans, pk, new, hv, pay⟩ := openPool_ok (p := p) val
  rw [pm.length_eq] at hv pay
  obtain ⟨_, inv, _⟩ := h.ledger
  obtain ⟨_, rep, _⟩ := inv.ledger
  have len := rep.layout.length
  refine ⟨ans.perm pm, ?_, new, hv.perm pm, ?_⟩
  · have cap := Fast.scale_le (bits p) p.n
    have sz := v.2.1
    change s.inner.frames.length ≤ bits p+2-0 at len
    simp only [reset, pm.length_eq, capacity] at pk ⊢
    omega
  have cheap := (Fast.rates (native p).w).2.2.2
  have rate := (cost_rates p).2.2.1
  have positive := (cost_rates p).2.2.2
  have term := Nat.mul_le_mul_right xs.length positive
  unfold budget at rate
  simp only [reset, pm.length_eq]
  rw [Nat.mul_assoc, Nat.mul_add (income p), Nat.mul_one]
  rw [Nat.mul_add (income p), Nat.mul_one] at pay
  omega

end Interval.OrderedKeys
