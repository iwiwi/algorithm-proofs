module

public import RangeMode.AgSnap

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I : Type} {e : Env I} {n : Nat} {v w : I → Tape} {x t s l : I → Nat}

theorem Tuple.bind (h : Tuple e n v t) (k : Eval (e.more n v) x s) :
    Eval e x (fun i => t i+s i) := by
  intro d ρ hp
  obtain ⟨b,C,hb⟩ := h.generate hp
  obtain ⟨c,D,hc⟩ := k (d+n) _ (hp.more (Nat.le_refl _) _)
  refine ⟨b.seq (c.seq (Block.mov d (d+n))),C+D+1,?_⟩
  intro i r m hr hv
  obtain ⟨u,gu,eu,ux⟩ := hb _ _ _ hr hv
  obtain ⟨v,gv,ev,vy⟩ := hc _ _ _ ((hr.extend hp eu).more ux) (gu.valid hv)
  refine ⟨_,(gu.seq (gv.seq (Goes.mov d (d+n)))).le ?_,?_,?_⟩
  · dsimp only
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.mul_le_mul_left C (by omega : t i+1≤t i+s i+1)
    have := Nat.mul_le_mul_left D (by omega : s i+1≤t i+s i+1)
    omega
  · exact ((ev.weaken (Nat.le_add_right ..)).trans eu).put (Nat.le_refl _) _
  simp [put,vy]

theorem Tuple.act (h : Tuple e n v t) (k : Act (e.more n v) w s) :
    Act e w (fun i => t i+s i) := by
  intro d ρ hp
  obtain ⟨b,C,hb⟩ := h.generate hp
  obtain ⟨c,D,hc⟩ := k (d+n) _ (hp.more (Nat.le_refl _) _)
  refine ⟨b.seq c,C+D,?_⟩
  intro i r m hr hv
  obtain ⟨u,gu,eu,ux⟩ := hb _ _ _ hr hv
  obtain ⟨v,gv,ev⟩ := hc _ _ _ ((hr.extend hp eu).more ux) (gu.valid hv)
  refine ⟨_,(gu.seq gv).le ?_,(ev.weaken (Nat.le_add_right ..)).trans eu⟩
  dsimp only
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem Snap.fields (e : Env I) (q : I → Cursor) :
    Snap (e.more 9 (fun i => (q i).regs)) q :=
  Snap.of_regs (fun _ hj => Know.field _ _ _ hj)

theorem SnapEval.consume {q : I → Cursor} {y : I → Int} (h : SnapEval e q t) (l : I → Nat)
    (k : ∀ {g : Env I}, Refines e g id → Snap (g.showing l) q → RingEval g y s) :
    RingEval e y (fun i => t i+s i) :=
  Tuple.bind h (k (e.more_refines _ _) (Snap.fields (e.showing l) q))

end RangeMode.AG
