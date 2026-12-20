module

public import Interval.Outer

@[expose] public section

namespace Interval.OrderedKeys

variable {τ : Domain}

variable {p : Params} {count cash : Nat} {xs : Pool τ.T} {s : Core τ} {i : Job τ.T} {k : Nat}

def StepOK (p : Params) (count cash : Nat) (xs : Pool τ.T) (r : Result (Core τ)) : Prop :=
  MaximumPacking xs r.answer ∧ r.peak ≤ capacity p ∧
    ∃ cash', Holds p (count+1) xs r.state cash' ∧ r.work + cash' ≤ cash + income p

theorem Holds.put (h : Holds p count xs s cash) (a : Legal p.n xs (.put i))
    (room : count+1 ≤ 2*p.n) :
    StepOK p count cash (i :: xs) (finishStep p s (.put i)) := by
  let z := grow s.tree i
  let g := label z.tree (bits p)
  let v := refresh (native p) s.slots g z.moved s.inner
  let u := Fast.advance (native p) v.state (.put (g i))
  have small : s.tree.size+2 < 2^(p.w+3) := by
    have := four_fits p
    have := h.size
    omega
  obtain ⟨shape, code, size, stable, amort, _⟩ :=
    grow_ok (p.w+3) i h.shape h.codes.ord h.codes.all small
  change Embeds z.tree (bits p) (i :: xs) at code
  change z.moved.length + z.tree.credit ≤ s.tree.credit + 12*(p.w+3) at amort
  have old : Embeds z.tree (native p).w xs :=
    ⟨code.ord, code.short, fun j m => code.all j (List.mem_cons_of_mem i m)⟩
  obtain ⟨c, inv, cashEq⟩ := h.ledger
  obtain ⟨⟨cr, refined, cost⟩, used⟩ := refresh_ok (p := native p)
    (queue := z.moved) (g := g) h.live h.handles (label_key _ _) (label_key _ _)
      old.bounded stable inv
  change v.work + cr ≤ c + 2*budget (native p)*z.moved.length at cost
  change v.peak ≤ peak (native p) at used
  have legal : Allowed (native p) (encode z.tree (bits p) xs) (.put (g i)) := by
    have upper := Embeds.bounded (w := native p) code
    refine ⟨⟨?_, ?_, ?_⟩, upper (g i) (List.mem_cons_self ..)⟩
    · unfold g; rw [label_key]; exact a.1
    · unfold g; rw [label_key, keys]; exact a.2.1
    · rw [encode_length]; exact a.2.2
  obtain ⟨ans, pk, cn, now, pay⟩ := Fast.advance_ok refined legal
  change u.work + cn ≤ budget (native p) + cr at pay
  change u.peak ≤ peak (native p) at pk
  have credit : z.moved.length + z.tree.credit + 1 ≤ s.tree.credit + rate p := by
    unfold rate; omega
  have space : s.used + (1+z.moved.length) + z.tree.credit ≤ 1 + rate p*(count+1) := by
    have := h.space
    rw [Nat.mul_succ]
    omega
  have transient := resident (used := s.used + (1+z.moved.length)) room (by omega)
  have validity : Valid p.n (i :: xs) := valid_edit h.live a
  refine ⟨code.optimal ans, ?_, cn + tokenBill p * z.tree.credit, ?_, ?_⟩
  · change s.used + (1+z.moved.length) + max v.peak u.peak ≤ capacity p
    omega
  · refine ⟨validity, shape, ?_, code, h.handles.put a, space, cn, now, rfl⟩
    change z.tree.size ≤ 2*(count+1)
    change z.tree.size = s.tree.size+2 at size
    have := h.size
    omega
  · have payAll := Nat.mul_le_mul_left (tokenBill p) credit
    have price := (cost_rates p).2.1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at payAll
    have coef : tokenBill p * z.moved.length =
        z.moved.length + 2*budget (native p) * z.moved.length := by
      unfold tokenBill; rw [Nat.add_mul, Nat.one_mul]
    change v.work + u.work + (1+z.moved.length) + (cn + tokenBill p * z.tree.credit) ≤ _
    have eq : tokenBill p = 1+2*budget (native p) := rfl
    omega

theorem Holds.del (h : Holds p count xs s cash) (a : Legal p.n xs (.del k))
    (room : count+1 ≤ 2*p.n) :
    StepOK p count cash (without xs k) (finishStep p s (.del k)) := by
  obtain ⟨c, inv, cashEq⟩ := h.ledger
  have legal : Allowed (native p) (encode s.tree (bits p) xs) (.del k) :=
    ⟨by change k ∈ _; rw [keys]; exact a, True.intro⟩
  obtain ⟨ans, pk, cn, now, pay⟩ := Fast.advance_ok inv legal
  change Optimal (without (encode s.tree (bits p) xs) k) 0 _ at ans
  change Fast.Invariant _ (without (encode s.tree (bits p) xs) k) _ _ at now
  rw [encode_without] at ans now
  have emb : Embeds s.tree (bits p) (without xs k) :=
    ⟨h.codes.ord, h.codes.short, fun j m => h.codes.all j (List.mem_filter.mp m).1⟩
  have low : k < p.n := by
    obtain ⟨j, m, eq⟩ := List.mem_map.mp a
    exact eq ▸ h.live.2.2 _ m
  have space : s.used+1+s.tree.credit ≤ 1 + rate p * (count+1) := by
    have := h.space
    rw [Nat.mul_succ]
    have : 1 ≤ rate p := Nat.le_add_right ..
    omega
  have temp := resident (used := s.used+1) room (by omega)
  refine ⟨emb.optimal ans, Nat.le_trans (Nat.add_le_add_left pk _) temp,
    cn + tokenBill p*s.tree.credit,
    ⟨valid_edit h.live a, h.shape, ?_, emb, h.handles.del low, space, cn, now, rfl⟩, ?_⟩
  · have := h.size
    simp only [finishStep]
    omega
  · have rateOk := (cost_rates p).2.2.1
    unfold budget at rateOk
    simp only [finishStep]
    omega

theorem Holds.edit {e : Edit τ.T} (h : Holds p count xs s cash) (a : Legal p.n xs e)
    (room : count+1 ≤ 2*p.n) :
    StepOK p count cash (applyEdit xs e) (finishStep p s e) := by
  cases e with
  | put => exact h.put a room
  | del => exact h.del a room

end Interval.OrderedKeys
