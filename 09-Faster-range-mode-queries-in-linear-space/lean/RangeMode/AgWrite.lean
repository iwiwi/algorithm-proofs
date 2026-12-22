module

public import RangeMode.AgAction

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {u v : I → Tape} {x y t s n : I → Nat}

theorem Ready.after {i : I} {k : Nat} {r m z ρ : Tape} (v : I → Tape)
    (hr : Ready e i (r ∘ ρ) m) (hp : Names e.d k ρ) (hz : EqTo k z r) :
    Ready (e.replace v) i (z ∘ ρ) (overlay (e.seen i) (v i) m) :=
  ⟨(hr.extend hp hz).regs,overlay_first _ _ _⟩

theorem Act.pull (h : Act e v t) (hf : Refines e g f) (he : ∀ j, g.seen j=e.seen (f j)) :
    Act g (fun j => v (f j)) (fun j => t (f j)) := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := h k ρ (fun _ hj => hp _ (Nat.lt_of_lt_of_le hj hf.size))
  refine ⟨b,C,?_⟩
  intro j r m hr hv
  rw [hf.same] at hv ⊢
  rw [he]
  exact hb _ _ _ (hf.ready j _ _ hr) hv

theorem Act.seq (h : Act e u t) (g : Act (e.replace u) v s) :
    Act e v (fun i => t i+s i) := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := h k ρ hp
  obtain ⟨c,D,hc⟩ := g k ρ hp
  refine ⟨b.seq c,C+D,?_⟩
  intro i r m hr hv
  obtain ⟨z,gz,ez⟩ := hb _ _ _ hr hv
  obtain ⟨w,gw,ew⟩ := hc _ _ _ (hr.after u hp ez) (gz.valid hv)
  change Goes (e.a i) _ _ _ _ (overlay (e.seen i) _ _) _ at gw
  rw [overlay_twice] at gw
  refine ⟨w,(gz.seq gw).le ?_,ew.trans ez⟩
  dsimp only
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem Act.thenDo (h : Act e u t) (g : Act (e.replace u) v t) : Act e v t :=
  (h.seq g).atTime 2 (by intro i; omega)

theorem Act.write (he : Room e) (hx : Know e x) (hy : Eval e y t)
    (hl : ∀ i, (e.a i).lo≤x i) (hu : ∀ i, x i<e.seen i) :
    Act e (fun i => put (e.m i) (x i) (y i)) t := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := hx k ρ hp
  obtain ⟨c,D,hc⟩ := hy (k+1) ρ (hp.weaken (Nat.le_succ _))
  refine ⟨b.seq (c.seq (Block.set k (k+1))),C+1+D,?_⟩
  intro i r m hr hv
  obtain ⟨z,gz,ez,hz⟩ := hb _ _ _ hr hv
  obtain ⟨w,gw,ew,hw⟩ := hc i z m (hr.extend hp ez) (gz.valid hv)
  have wx := (ew _ (Nat.lt_succ_self _)).trans hz
  have gs := Goes.set (a:=e.a i) (r:=w) (m:=m) (i:=k) (k+1)
    (by rw [wx]; exact Nat.lt_of_lt_of_le (hu i) (he.mem i))
    (by rw [wx]; exact hl i)
  rw [wx,hw] at gs
  rw [overlay_write hr.mem (hu i)]
  refine ⟨w,(gz.seq (gw.seq gs)).le ?_,(ew.weaken (Nat.le_succ _)).trans ez⟩
  dsimp only
  rw [Nat.mul_one,Nat.add_mul]
  have := Nat.le_mul_of_pos_right (C+1) (by omega : 0<t i+1)
  omega

theorem Act.scratch (h : Act e v t) (use : Eval (e.replace v) x t)
    (clear : Act (e.replace v) e.m t) : Eval e x t := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := h k ρ hp
  obtain ⟨c,D,hc⟩ := use k ρ hp
  obtain ⟨d,F,hd⟩ := clear (k+1) ρ (hp.weaken (Nat.le_succ _))
  refine ⟨b.seq (c.seq d),C+(D+F),?_⟩
  intro i r m hr hv
  obtain ⟨z,gz,ez⟩ := hb _ _ _ hr hv
  have hh := hr.after v hp ez
  obtain ⟨w,gw,ew,wx⟩ := hc _ _ _ hh (gz.valid hv)
  obtain ⟨q,gq,eq⟩ := hd _ _ _ (hh.extend hp ew) (gw.valid (gz.valid hv))
  simp only [Env.replace,overlay_twice,overlay_eq hr.mem] at gq
  rw [Nat.add_mul,Nat.add_mul D]
  exact ⟨q,gz.seq (gw.seq gq),(eq.weaken (Nat.le_succ _)).trans (ew.trans ez),
    (eq k (Nat.lt_succ_self _)).trans wx⟩

end RangeMode.AG
