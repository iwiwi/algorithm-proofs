module

public import Sorting.Alignment
public import Sorting.Log

@[expose] public section

/-!
# Exact savings from an aligned pair, including the finishing prices
-/

namespace Sorting.Match
noncomputable section

structure Control (L B b θ T : ℝ) (k p : ℕ) : Prop where
  lp : 0 < L
  bB : 100*b ≤ B
  smallθ : θ ≤ 1/2^44
  nnθ : 0 ≤ θ
  penalty : (2:ℝ)^45 * B * θ ≤ b/2^20
  dyad : T = (1-b)*2^k
  size : L ≤ 8192*T
  power : 2^24 ≤ p

structure Out where
  short : Span
  long : Span
  mark : Option ℕ

def Out.rev (o : Out) : Out := ⟨o.short.rev,o.long.rev,o.mark⟩

structure Valid (s a : Span) (L B b θ : ℝ) (p : ℕ) (o : Out) (n : ℕ) : Prop where
  inS : o.short.Inside s
  inA : o.long.Inside a
  minS : L*b^p ≤ o.short.len
  minA : L*b^p ≤ o.long.len
  ticket : ∀ k, o.mark = some k → o.short.len = (1-b)*2^k
  cost : (n:ℝ) + (o.short.ticket o.mark).charge L B θ +
      (o.long.ticket none).charge L B θ ≤ lg s.len + lg a.len + 2*B - b/4

def Handles (s a : Span) (L B b θ : ℝ) (p : ℕ) (x y : ℝ) (o : Out) (n : ℕ) :=
  o.short.Has x ∧ o.long.Has y ∧ Valid s a L B b θ p o n

variable {s a : Span} {L B b θ T : ℝ} {k p : ℕ}

theorem Handles.rev {x y : ℝ} {o : Out} {n : ℕ}
    (h : Handles s.rev a.rev L B b θ p (-x) (-y) o n) :
    Handles s a L B b θ p x y o.rev n := by
  obtain ⟨hs,ha,hi,hj,h₁,h₂,hk,hc⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [neg_neg] using! o.short.rev_has hs
  · simpa only [neg_neg] using! o.long.rev_has ha
  · simpa only [Span.rev_rev] using! hi.rev
  · simpa only [Span.rev_rev] using! hj.rev
  · simpa only [Out.rev,Span.rev_len] using! h₁
  · simpa only [Out.rev,Span.rev_len] using! h₂
  · simpa only [Out.rev,Span.rev_len] using! hk
  · simpa only [Out.rev,Span.ticket,Span.rev_len] using! hc

namespace Control

theorem fail (c : Control L B b θ T k p)
    (hb : 0 < b) (hb' : b ≤ 1/2)
    {U V : Box} {d e j : ℕ}
    (hu : U.xs.Inside s ∧ U.ys.Inside a)
    (hw : T/2 ≤ U.wx ∧ T/2 ≤ U.wy)
    (hvol : (2:ℝ)^e*U.area ≤ (1-b/2)*(s.len*a.len))
    (h : U.Separated V (b/2^20) (Box.fuel (b/2^20)) d j) :
    Valid s a L B b θ p ⟨V.xs,V.ys,none⟩ (j+e) := by
  have hx : L ≤ 16384*U.wx := by linarith only [c.size,hw.1]
  have hy : L ≤ 16384*U.wy := by linarith only [c.size,hw.2]
  have hB : 0 ≤ B := by linarith only [hb,c.bB]
  have he := h.charge c.lp hB c.nnθ c.smallθ c.penalty hx hy
  have hcost := cost_minus (mul_pos s.pos a.pos) U.ap hvol (by positivity)
  rw [lg_mul s.pos a.pos] at hcost
  obtain ⟨hxl,hyl⟩ := h.length hx hy
  refine ⟨h.keep.sub.proj.1.trans hu.1,h.keep.sub.proj.2.trans hu.2,
    pair_floor c.lp hb hb' c.power h.count V.wxp hxl,
    pair_floor c.lp hb hb' c.power h.count V.wyp hyl, by simp,?_⟩
  simp only [Span.ticket,Box.xs_len,Box.ys_len,Ticket.charge,Nat.cast_add]
  linarith only [he,hcost,hb]

theorem hit (c : Control L B b θ T k p) (h : Aligned s a T b) :
    Valid s a L B b θ p ⟨h.hitS,h.hitA,some k⟩ 3 := by
  have hb' : b ≤ 1/2 := by linarith only [h.small]
  have hi : 0 ≤ B := by linarith only [c.bB,h.bp]
  have hc := cost_plus (d := 3) (mul_pos s.pos a.pos)
    (mul_pos h.hitS.pos h.hitA.pos) (e := 6*b) (by norm_num;exact h.hit_bound)
    (by linarith only [h.bp])
  rw [lg_mul h.hitS.pos h.hitA.pos,lg_mul s.pos a.pos] at hc
  have hl := h.hit_len.1.trans c.dyad
  have hp := mark_price k h.bp hb'
  rw [← hl] at hp
  have hs : L/h.hitS.len ≤ 16384*(25:ℝ)^0 := by
    rw [div_le_iff₀ h.hitS.pos,pow_zero,h.hit_len.1]
    linarith only [h.tp,c.size]
  have ha : L/h.hitA.len ≤ 16384*(25:ℝ)^0 := by
    rw [div_le_iff₀ h.hitA.pos,pow_zero,h.hit_len.2]
    linarith only [h.reach_lb,c.size]
  have he := mul_le_mul_of_nonneg_left
    (Box.moment (div_pos c.lp h.hitA.pos) c.nnθ c.smallθ 0 ha) hi
  rw [pow_zero] at he
  refine ⟨h.hit_inside.1,h.hit_inside.2,
    pair_floor c.lp h.bp hb' c.power (Nat.zero_le _) h.hitS.pos hs,
    pair_floor c.lp h.bp hb' c.power (Nat.zero_le _) h.hitA.pos ha,?_,?_⟩
  · intro j hj
    obtain rfl := Option.some.inj hj
    exact hl
  · simp only [Span.ticket,Ticket.charge]
    have hpen := c.penalty
    norm_num at hc he hpen ⊢
    have hx : B * (L / h.hitA.len) ^ θ ≤ B + b := by
      linarith! only [he,hpen,h.bp]
    linarith! only [hp,hc,hx,c.bB,h.bp]

end Control

variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x y : Ω → ℝ}

theorem failure (c : Control L B b θ T k p)
    (hb : 0 < b) (hb' : b ≤ 1/2) (cx : Cuts f P x) (cy : Cuts f P y)
    {U : Box} {e : ℕ}
    (hu : U.xs.Inside s ∧ U.ys.Inside a)
    (hw : T/2 ≤ U.wx ∧ T/2 ≤ U.wy)
    (hvol : (2:ℝ)^e*U.area ≤ (1-b/2)*(s.len*a.len))
    (hm : ∀ ω, P ω → U.Has (x ω) (y ω)) :
    Game f P (fun ω o n => Handles s a L B b θ p (x ω) (y ω) o (n+e)) := by
  apply (Box.separate cx cy hm (q := b/2^20) (by positivity)).ret
    (fun out _ => ⟨out.1.xs,out.1.ys,none⟩)
  intro ω _ out j ho
  exact ⟨ho.1.proj.1,ho.1.proj.2,c.fail hb hb' hu hw hvol ho.2⟩

/-- The first comparison has already been paid. The long item lies below
the short item in the selected orientation. -/
theorem oriented (c : Control L B b θ T k p) (h : Aligned s a T b)
    (cx : Cuts f P x) (cy : Cuts f P y)
    (hm : ∀ ω, P ω → s.Has (x ω) ∧ a.Has (y ω) ∧ y ω ≤ x ω) :
    Game f P (fun ω o n => Handles s a L B b θ p (x ω) (y ω) o (n+1)) := by
  have hb' : b ≤ 1/2 := by linarith only [h.small]
  apply cx.test (s.lo+T)
  · apply failure c h.bp hb' (cx.restrict (fun _ h => h.1)) (cy.restrict (fun _ h => h.1))
      (e := 2) h.first_inside h.first_size (by norm_num;exact h.first_bound)
    intro ω hω
    obtain ⟨hs,ha,hxy⟩ := hm ω hω.1
    exact ⟨hω.2,hs.2,ha.1,hxy.trans hs.2,hxy⟩
  · apply (cy.restrict (fun _ h => h.1)).test (a.lo + reach s a T b)
    · apply failure c h.bp hb' (cx.restrict (fun _ h => h.1.1)) (cy.restrict (fun _ h => h.1.1))
        (e := 3) h.second_inside h.second_size (by norm_num;exact h.second_bound)
      intro ω hω
      obtain ⟨hs,_,hxy⟩ := hm ω hω.1.1
      exact ⟨hs.1,hω.1.2,hω.2,hxy.trans hω.1.2,hxy⟩
    · apply Game.done ⟨h.hitS,h.hitA,some k⟩
      intro ω hω
      obtain ⟨hs,ha,_⟩ := hm ω hω.1.1
      exact ⟨⟨hs.1,hω.1.2⟩,⟨ha.1,hω.2⟩,c.hit h⟩

/-- A single precommitted tree for both comparison outcomes. -/
theorem pair (c : Control L B b θ T k p) (h : Aligned s a T b) (h' : Aligned s.rev a.rev T b)
    (cx : Cuts f P x) (cy : Cuts f P y) (q : Q)
    (order : ∀ ω, P ω → (f ω q = true → y ω ≤ x ω) ∧ (f ω q = false → x ω ≤ y ω))
    (hm : ∀ ω, P ω → s.Has (x ω) ∧ a.Has (y ω)) :
    Game f P (fun ω => Handles s a L B b θ p (x ω) (y ω)) := by
  apply Game.ask q
  · apply oriented c h (cx.restrict fun _ h => h.1) (cy.restrict fun _ h => h.1)
    exact fun ω hw => ⟨(hm ω hw.1).1,(hm ω hw.1).2,(order ω hw.1).1 hw.2⟩
  · let P' (ω : Ω) := P ω ∧ f ω q = false
    have hv (ω : Ω) (hw : P' ω) :=
      And.intro (s.rev_has (hm ω hw.1).1)
        (And.intro (a.rev_has (hm ω hw.1).2) (neg_le_neg ((order ω hw.1).2 hw.2)))
    apply (oriented c h' (cx.neg.restrict fun _ h => h.1) (cy.neg.restrict fun _ h => h.1) hv).ret
      (fun o _ => o.rev)
    exact fun _ _ _ _ hh => Handles.rev hh

end
end Sorting.Match
