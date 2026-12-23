module

public import Inv.Parent

@[expose] public section
namespace Inv.RAM
open E

/-- Parents already handled are replaced by their two children in the same region. -/
structure AtParent (q : Scale) (b a p : Nat) (m : Heap) (xs : List Nat)
    (i : Nat) (u : Heap) : Prop extends Stable q m u where
  acc : u 1 0 = m 1 0 + due xs b a i
  done : Rows q u xs b a (2*i)
  rest : ∀ j, i ≤ j → j < p →
    Holds q.R q.L (u 3) (place j (b*(a*2))) (row xs b (a*2) j)

variable {q : Scale} {m v u : Heap} {r : Tape} {b a p i j : Nat}
  {xs : List Nat}

theorem AtParent.next (lay : Level q b (a*2) p) (hi : i < p)
    (hp : xs.Perm (List.range q.N)) (h : AtParent q b a p m xs i u)
    (hs : Stable q u v)
    (hr : Region u v (place i (b*(a*2))) (place (i+1) (b*(a*2))))
    (hf : Splitting q a (place i (b*(a*2))) (b*a) (u 1 0) v (row xs b (a*2) i)) :
    AtParent q b a p m xs (i+1) v := by
  refine ⟨h.toStable.trans hs,?_,?_,?_⟩
  · rw [hf.answer,h.acc,due,due,total_succ,Nat.add_assoc]
  · intro j hj
    by_cases h0 : j < 2*i
    · apply (h.done j h0).congr q.lpos
      intro k hk
      rw [lay.next.length hp (by omega)] at hk
      have he := place_later h0 (b*a)
      rw [place_left] at he
      have := lay.next.sp
      exact hr _ (.inl (by omega))
    by_cases h1 : j = 2*i
    · rw [h1,place_left,← child_low _ _ _ _ lay.next.ap]
      exact hf.lo
    · rw [show j = 2*i+1 by omega,place_right,← child_high _ _ _ _ lay.next.ap]
      exact hf.hi
  · intro j hj htop
    apply (h.rest j (by omega) htop).congr q.lpos
    intro k _
    have he := place_later (show i < j by omega) (b*(a*2))
    rw [← place_next] at he
    exact hr _ (.inr (by omega))

theorem div_sum_bound (k z w : Nat) (hw : 0 < w) : k*(z/w) ≤ k*z/w := by
  rw [Nat.le_div_iff_mul_le hw, Nat.mul_assoc]
  exact Nat.mul_le_mul_left k (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _)

theorem levelCost (lay : Level q b (a*2) p) :
    (reg 3 / reg 15).cost + 2 + 2*p + p*(240*(b*(a*2)/q.L+1)) ≤
      250*(p+q.N/q.L) := by
  have h := div_sum_bound p (b*(a*2)) q.L q.lpos
  rw [lay.cover] at h
  have hp := lay.pp
  change 3 + 2 + 2*p + _ ≤ _
  rw [Nat.mul_left_comm p 240,Nat.mul_add p _ 1,Nat.mul_one]
  omega

theorem runLevel (args : LevelArgs q b a r) (lay : Level q b (a*2) p)
    (hp : xs.Perm (List.range q.N))
    (hc : Rows q m xs b (a*2) p) (ht : Table q m)
    (hb : m 1 0 + pending xs b (a*2) p ≤ q.N*q.N) :
    ∃ v, Run q.w q.s levelCode r m v (250*(p+q.N/q.L)) ∧
      Stable q m v ∧ Rows q v xs b a (2*p) ∧
        v 1 0 + pending xs b a (2*p) = m 1 0 + pending xs b (a*2) p := by
  have he : Eval q.w q.s r m (reg 3 / reg 15) p := by
    apply Eval.change (args.en.div (.regEq args.size (q.small lay.size)) lay.sp)
    rw [← lay.cover, Nat.mul_div_cancel _ lay.sp]
  have h0 : AtParent q b a p m xs 0 m := by
    refine ⟨⟨rfl,ht⟩, by simp [due], ?_, fun j _ hj => hc j hj⟩
    intro j hj
    omega
  have step : ∀ i, i < p → ∀ u, AtParent q b a p m xs i u →
      ∃ v, Run q.w q.s parentCode (put r 16 i) u v (240*(b*(a*2)/q.L+1)) ∧
        AtParent q b a p m xs (i+1) v := by
    intro i hi u hu
    have hi' : LevelArgs q b a (put r 16 i) :=
      ⟨args.toConfig.extend _ _ (by decide),by simp +decide [args.threshold],
        by simp +decide [args.size]⟩
    have hle : u 1 0 ≤ q.N*q.N := by
      have h : due xs b a i ≤ due xs b a p := total_prefix (by omega)
      rw [pending_step _ _ _ _ lay.next.ap] at hb
      rw [hu.acc]
      omega
    obtain ⟨v,hv,hs,hr,hf⟩ := runParent hi' lay hi put_eq hp
      (hu.rest i (Nat.le_refl _) hi) hu.table hle
    exact ⟨v,hv,hu.next lay hi hp hs hr hf⟩
  obtain ⟨u,hu,hf⟩ := Run.loopState (AtParent q b a p m xs)
    (240*(b*(a*2)/q.L+1)) he h0 step (levelCost lay)
  exact ⟨u,hu,hf.toStable,hf.done,by rw [hf.acc,pending_step _ _ _ _ lay.next.ap,Nat.add_assoc]⟩

end Inv.RAM
