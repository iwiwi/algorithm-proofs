module

public import Sorting.Pooling.PairPrice

@[expose] public section

/-!
# The comparison and two threshold tests with a fixed fraction of capital saved
-/

namespace Sorting.Pooling.Pair
noncomputable section

def reward (B : ℝ) := 24*B/100

structure Out where
  short : Span
  long : Span
  mark : Option ℕ

def Out.rev (o : Out) : Out := ⟨o.short.rev,o.long.rev,o.mark⟩

structure Valid (s a : Span) (L B θ : ℝ) (o : Out) (n : ℕ) : Prop where
  inS : o.short.Inside s
  inA : o.long.Inside a
  minS : L*(margin B)^200 ≤ o.short.len
  minA : L*(margin B)^200 ≤ o.long.len
  ticket : ∀ k, o.mark = some k → o.short.len = (1-margin B)*2^k
  cost : (n:ℝ) + (o.short.ticket o.mark).charge L B θ +
      (o.long.ticket none).charge L B θ ≤ lg s.len + lg a.len + 2*B - reward B

def Handles (s a : Span) (L B θ : ℝ) (x y : ℝ) (o : Out) (n : ℕ) :=
  o.short.Has x ∧ o.long.Has y ∧ Valid s a L B θ o n

variable {s a : Span} {L B θ T : ℝ} {k : ℕ}

theorem Handles.rev {x y : ℝ} {o : Out} {n : ℕ}
    (h : Handles s.rev a.rev L B θ (-x) (-y) o n) :
    Handles s a L B θ x y o.rev n := by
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

theorem fail (c : Control L B θ T k)
    {U V : Box} {d e j : ℕ}
    (hu : U.xs.Inside s ∧ U.ys.Inside a)
    (hw : T/2 ≤ U.wx ∧ T/2 ≤ U.wy)
    (hvol : (2:ℝ)^e*U.area ≤ (1-997*tilt B/1000)*(s.len*a.len))
    (h : Isolated U V (margin B) (fee B) (Box.fuel (margin B)) d j) :
    Valid s a L B θ ⟨V.xs,V.ys,none⟩ (j+e) := by
  have he := c.fail_charge hw h
  have hcost := cost_le (d := e) (e := -(997*tilt B/1000))
    (mul_pos s.pos a.pos) U.ap (by rwa [← sub_eq_add_neg])
  rw [lg_mul s.pos a.pos,tilt] at hcost
  have hz : (e:ℝ) + lg U.area - (lg s.len+lg a.len) ≤ -997*B/4000 := by
    apply (mul_le_mul_iff_of_pos_right ln_positive).mp
    linarith only [hcost]
  obtain ⟨hxl,hyl⟩ := c.widths hw h
  refine ⟨h.keep.sub.proj.1.trans hu.1,h.keep.sub.proj.2.trans hu.2,
    floor_length c.lp (margin_p c.bp) c.thickness h.count V.wxp hxl,
    floor_length c.lp (margin_p c.bp) c.thickness h.count V.wyp hyl, by simp,?_⟩
  simp only [Span.ticket,Box.xs_len,Box.ys_len,Ticket.charge,Nat.cast_add,reward]
  linarith only [he,hz,c.bp]

theorem hit (c : Control L B θ T k) (h : Aligned s a T (tilt B)) :
    Valid s a L B θ ⟨h.hitS,h.hitA,some k⟩ 3 := by
  have hc := cost_le (d := 3) (mul_pos s.pos a.pos)
    (mul_pos h.hitS.pos h.hitA.pos) (e := 3004*tilt B/1000)
      (by norm_num;exact h.hit_bound)
  rw [lg_mul h.hitS.pos h.hitA.pos,lg_mul s.pos a.pos,show 3004*tilt B/1000 =
    (3004*B/4000)*Real.log 2 by unfold tilt;ring] at hc
  have hz : (↑(3:ℕ):ℝ) + (lg h.hitS.len+lg h.hitA.len) - (lg s.len+lg a.len) ≤
      3004*B/4000 := by
    apply (mul_le_mul_iff_of_pos_right ln_positive).mp
    linarith only [hc]
  have hl := h.hit_len.1.trans c.dyad
  have hp := mark_price k (margin_p c.bp) c.thickness
  rw [← hl] at hp
  have hs : L/h.hitS.len ≤ (2:ℝ)^46*25^0 := by
    rw [div_le_iff₀ h.hitS.pos,pow_zero,h.hit_len.1]
    linarith only [h.tp,c.size]
  have ha : L/h.hitA.len ≤ (2:ℝ)^46*25^0 := by
    rw [div_le_iff₀ h.hitA.pos,pow_zero,h.hit_len.2]
    linarith only [h.reach_lb,c.size]
  have he := mul_le_mul_of_nonneg_left (powers (div_pos c.lp h.hitA.pos) c.tp c.ts ha) c.bp.le
  rw [work_zero,mul_zero,add_zero] at he
  refine ⟨h.hit_inside.1,h.hit_inside.2,
    floor_length c.lp (margin_p c.bp) c.thickness (Nat.zero_le _) h.hitS.pos hs,
    floor_length c.lp (margin_p c.bp) c.thickness (Nat.zero_le _) h.hitA.pos ha,?_,?_⟩
  · intro j hj
    obtain rfl := Option.some.inj hj
    exact hl
  · simp only [Span.ticket,Ticket.charge,reward]
    rw [margin] at hp
    linarith only [hz,hp,he,c.bp]

end Control

variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x y : Ω → ℝ}

theorem failure (c : Control L B θ T k)
    (cx : Cuts f P x) (cy : Cuts f P y)
    {U : Box} {e : ℕ}
    (hu : U.xs.Inside s ∧ U.ys.Inside a)
    (hw : T/2 ≤ U.wx ∧ T/2 ≤ U.wy)
    (hvol : (2:ℝ)^e*U.area ≤ (1-997*tilt B/1000)*(s.len*a.len))
    (hm : ∀ ω, P ω → U.Has (x ω) (y ω)) :
    Game f P (fun ω o n => Handles s a L B θ (x ω) (y ω) o (n+e)) := by
  apply (isolate cx cy hm (margin_p c.bp) (fee_p c.bp).le).ret
    (fun out _ => ⟨out.1.xs,out.1.ys,none⟩)
  intro ω _ out j ho
  exact ⟨ho.1.proj.1,ho.1.proj.2,c.fail hu hw hvol ho.2⟩

/-- The first comparison has already been paid. The long item lies below
the short item in the selected orientation. -/
theorem oriented (c : Control L B θ T k) (h : Aligned s a T (tilt B))
    (cx : Cuts f P x) (cy : Cuts f P y)
    (hm : ∀ ω, P ω → s.Has (x ω) ∧ a.Has (y ω) ∧ y ω ≤ x ω) :
    Game f P (fun ω o n => Handles s a L B θ (x ω) (y ω) o (n+1)) := by
  apply cx.test (s.lo+T)
  · apply failure c (cx.restrict (fun _ h => h.1)) (cy.restrict (fun _ h => h.1))
      (e := 2) h.first_inside h.first_size (by norm_num;exact h.first_bound)
    intro ω hω
    obtain ⟨hs,ha,hxy⟩ := hm ω hω.1
    exact ⟨hω.2,hs.2,ha.1,hxy.trans hs.2,hxy⟩
  · apply (cy.restrict (fun _ h => h.1)).test (a.lo + reach s a T (tilt B))
    · apply failure c (cx.restrict (fun _ h => h.1.1)) (cy.restrict (fun _ h => h.1.1))
        (e := 3) h.second_inside h.second_size (by norm_num;exact h.second_bound)
      intro ω hω
      obtain ⟨hs,_,hxy⟩ := hm ω hω.1.1
      exact ⟨hs.1,hω.1.2,hω.2,hxy.trans hω.1.2,hxy⟩
    · apply Game.done ⟨h.hitS,h.hitA,some k⟩
      intro ω hω
      obtain ⟨hs,ha,_⟩ := hm ω hω.1.1
      exact ⟨⟨hs.1,hω.1.2⟩,⟨ha.1,hω.2⟩,c.hit h⟩

/-- A single precommitted tree for both comparison outcomes. -/
theorem pair (c : Control L B θ T k) (h : Aligned s a T (tilt B)) (h' : Aligned s.rev a.rev T (tilt B))
    (cx : Cuts f P x) (cy : Cuts f P y) (q : Q)
    (order : ∀ ω, P ω → (f ω q = true → y ω ≤ x ω) ∧ (f ω q = false → x ω ≤ y ω))
    (hm : ∀ ω, P ω → s.Has (x ω) ∧ a.Has (y ω)) :
    Game f P (fun ω => Handles s a L B θ (x ω) (y ω)) := by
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
end Sorting.Pooling.Pair
