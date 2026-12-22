module

public import RangeMode.AgFrameLoop

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {d n j t x y : I → Nat} {v : I → Rows} {s z : I → Tape} {w : I → List Nat}

theorem Act.casesLE (hx : Know e x) (hy : Know e y)
    (hl : Act (e.cut (fun i => x i ≤ y i)) (fun j => z j.val) (fun j => t j.val))
    (hr : Act (e.cut (fun i => y i < x i)) (fun j => z j.val) (fun j => t j.val)) :
    Act e z t := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := hx k ρ hp
  obtain ⟨c,D,hc⟩ := hy (k+1) ρ (hp.weaken (Nat.le_succ _))
  obtain ⟨l,L,le⟩ := hl k ρ hp
  obtain ⟨f,F,fe⟩ := hr k ρ hp
  refine ⟨b.seq (c.seq (Block.branch k (k+1) l f)),(C+D+2)+(L+F),?_⟩
  intro i r m hh hv
  obtain ⟨u,gu,eu,ux⟩ := hb i r m hh hv
  obtain ⟨v,gv,ev,vy⟩ := hc i u m (hh.extend hp eu) (gu.valid hv)
  have vx := (ev _ (Nat.lt_succ_self _)).trans ux
  have va := gv.valid (gu.valid hv)
  have eq := (ev.weaken (Nat.le_succ _)).trans eu
  have vh := hh.extend hp eq
  rcases show x i≤y i ∨ y i<x i by omega with h|h
  · obtain ⟨q,gq,eq'⟩ := le ⟨i,h⟩ v m ⟨vh.regs,vh.mem⟩ va
    refine ⟨q,(gu.seq (gv.seq (Goes.yes (i:=k) (j:=k+1)
      (by rw [vx,vy]; exact h) gq))).le ?_,eq'.trans eq⟩
    dsimp only
    rw [Nat.mul_one,Nat.mul_one,Nat.add_mul,Nat.add_mul L F]
    have := Nat.le_mul_of_pos_right (C+D+2) (by omega : 0<t i+1)
    omega
  obtain ⟨q,gq,eq'⟩ := fe ⟨i,h⟩ v m ⟨vh.regs,vh.mem⟩ va
  refine ⟨q,(gu.seq (gv.seq (Goes.no (i:=k) (j:=k+1)
    (by rw [vx,vy]; exact h) gq))).le ?_,eq'.trans eq⟩
  dsimp only
  rw [Nat.mul_one,Nat.mul_one,Nat.add_mul,Nat.add_mul L F]
  have := Nat.le_mul_of_pos_right (C+D+2) (by omega : 0<t i+1)
  omega


theorem Pad.cut (h : Pad e d n) (P : I → Prop) :
    Pad (e.cut P) (fun j => d j.val) (fun j => n j.val) :=
  ⟨h.room.cut _,h.base.cut _,fun _ => h.low _,fun _ => h.fit _⟩

theorem Refines.cutOf {P : I → Prop} {Q : J → Prop} (h : Refines e g f)
    (hf : ∀ j, Q j → P (f j)) :
    Refines (e.cut P) (g.cut Q) (fun j => ⟨f j.val,hf _ j.property⟩) :=
  ⟨h.size,fun _ => h.same _,fun _ => h.seen _,fun _ => h.top _,fun _ => h.mem _,
    fun j r m hr => by
      have hv := h.ready j.val r m ⟨hr.regs,hr.mem⟩
      exact ⟨hv.regs,hv.mem⟩⟩

theorem Emit.casesLE (hx : Know e x) (hy : Know e y)
    (hl : Emit (e.cut (fun i => x i ≤ y i)) (fun j => w j.val) (fun j => t j.val))
    (hr : Emit (e.cut (fun i => y i < x i)) (fun j => w j.val) (fun j => t j.val)) :
    Emit e w t := by
  intro J g f d hf hp
  apply Act.casesLE ((hx.pull hf).pull hp.fixed) ((hy.pull hf).pull hp.fixed)
  · exact hl (g:=g.cut (fun i => x (f i)≤y (f i))) (d:=fun j => d j.val)
      (f:=fun j => ⟨f j.val,j.property⟩) (hf.cutOf (Q:=fun i => x (f i)≤y (f i)) (fun _ h => h)) (hp.cut _)
  exact hr (g:=g.cut (fun i => y (f i)<x (f i))) (d:=fun j => d j.val)
      (f:=fun j => ⟨f j.val,j.property⟩) (hf.cutOf (Q:=fun i => y (f i)<x (f i)) (fun _ h => h)) (hp.cut _)

theorem Emit.array (hn : Know e n)
    (step : ∀ {J : Type} {g : Env J} {f : J → I} {j b : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Placed g b (fun i => n (f i)) (fun i => v (f i)) j →
      Emit g (fun i => v (f i) (j i)) (fun i => s (f i) (j i))) :
    Emit e (fun i => bundle (n i) (v i)) (fun i => n i+total (n i) (s i)) := by
  intro J g f d hf hp
  exact hp.loopRows (hn.pull hf) (s:=fun i => s (f i)) (fun hg => step (hf.trans hg))

theorem Emit.independent (hn : Know e n)
    (step : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Emit g (fun i => v (f i) (j i)) (fun i => s (f i) (j i))) :
    Emit e (fun i => bundle (n i) (v i)) (fun i => n i+total (n i) (s i)) :=
  Emit.array hn (fun hf hj hi _ => step hf hj hi)

end RangeMode.AG
