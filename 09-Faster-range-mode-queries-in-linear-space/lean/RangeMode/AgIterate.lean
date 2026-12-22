module

public import RangeMode.AgIter

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe
variable {I : Type} {e : Env I} {n initial : I → Nat} {s k : Nat}
  {v : I → Nat → Tape} {τ : I → Nat → Nat} {ρ : Tape}

def beginLoop (k : Nat) (count init : Block) : Block :=
  count.seq ((Block.lit (k+1) 1).seq ((Block.lit (k+2) 0).seq init))

theorem init_loop (he : Room e) (hn : Know e n) (hp : Names e.d k ρ)
    (h : Tuple e s (fun i => v i 0) initial) :
    ∃ (b : Block) (C : Nat), ∀ i r m, Ready e i (r ∘ ρ) m → Valid (e.a i).w ⟨0,r,m⟩ →
      ∃ u, Goes (e.a i) b r m u m (C*(initial i+1)) ∧ InLoop e n s v k ρ i r m 0 u m := by
  obtain ⟨b,B,hb⟩ := hn k ρ hp
  obtain ⟨c,C,hc⟩ := h.generate (hp.weaken (by omega : k≤k+3))
  refine ⟨beginLoop k b c,B+2+C,?_⟩
  intro i r m hr hv
  obtain ⟨u,gu,eu,hu⟩ := hb i r m hr hv
  have gw := gu.seq ((Goes.lit (k+1) (by have := he.width i; omega : 1<2^(e.a i).w)).seq
    (Goes.lit (k+2) (Nat.pow_pos (by decide) : 0<2^(e.a i).w)))
  let w := put (put u (k+1) 1) (k+2) 0
  have ew : EqTo k w r := (eu.put (Nat.le_succ _) _).put (by omega) _
  obtain ⟨z,gz,ez,sz⟩ := hc i w m (hr.extend hp ew) (gw.valid hv)
  have gr := gu.seq ((Goes.lit (k+1) (by have := he.width i; omega : 1<2^(e.a i).w)).seq
    ((Goes.lit (k+2) (Nat.pow_pos (by decide) : 0<2^(e.a i).w)).seq gz))
  have er := (ez.weaken (by omega : k≤k+3)).trans ew
  refine ⟨z,gr.le ?_,er,rfl,?_,?_,?_,sz,hr.extend hp er,gr.valid hv⟩
  · dsimp only; rw [Nat.add_mul,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (B+2) (by omega : 0<initial i+1)
    omega
  · rw [ez _ (by omega)]; simp [w,put,hu]
  · rw [ez _ (by omega)]; simp [w,put]
  rw [ez _ (by omega)]; simp [w,put]

theorem iter_loop (hp : Names e.d k ρ)
    (h : Tuple (e.iter n s v) s (fun p => v p.i (p.j+1)) (fun p => τ p.i p.j)) :
    ∃ (b : Block) (C : Nat), ∀ i r m u, InLoop e n s v k ρ i r m 0 u m →
      ∃ z, Goes (e.a i) b u m z m (1+total (n i) (fun j => C*(τ i j+1)+s+3)) ∧
        InLoop e n s v k ρ i r m (n i) z m := by
  obtain ⟨b,C,hb⟩ := h.generate (hp.more (by omega : k≤k+2) (1+s))
  refine ⟨Block.loop (k+2) k (again k s b),C,?_⟩
  intro i r m u h₀
  have step : ∀ j<n i, ∀ w y, InLoop e n s v k ρ i r m j w y → w (k+2)<w k ∧
      ∃ z z', Goes (e.a i) (again k s b) w y z z' (C*(τ i j+1)+s+1) ∧
      InLoop e n s v k ρ i r m (j+1) z z' := by
    intro j hj w y hw
    obtain ⟨d,gd,ed,sd⟩ := hb ⟨i,j,hj⟩ w y (hw.inputs hj) hw.legal
    obtain ⟨z,gz,hz⟩ := hw.next hj hp gd ed sd
    exact ⟨by rw [hw.index,hw.limit]; exact hj,z,y,gz,hz⟩
  obtain ⟨z,y,gz,hz⟩ := Goes.times h₀ (fun _ _ h => by rw [h.index,h.limit]; exact Nat.le_refl _) step
  rw [hz.same] at gz hz
  exact ⟨z,gz,hz⟩

theorem iter_bill (C D s n a : Nat) (t : Nat → Nat) :
    C*(a+1)+(1+total n (fun j => D*(t j+1)+s+3)+1) ≤
      (C+D+(s+3)+2)*(a+n+total n t+1) := by
  simp only [total_add,total_const,total_scale,Nat.mul_one]
  have := Nat.mul_le_mul_left D (by omega : n+total n t ≤ a+n+total n t+1)
  have := Nat.mul_le_mul_left C (by omega : a+1 ≤ a+n+total n t+1)
  have := Nat.mul_le_mul_left (s+3) (by omega : n ≤ a+n+total n t+1)
  rw [Nat.mul_add D n] at *
  rw [Nat.mul_add D (total n t),Nat.mul_comm n s]
  simp only [Nat.add_mul] at *
  omega

/-- Compile an invariant with any fixed number of registers. The user
supplies only scalar routines, each implemented in the instruction model.
The sum is over the actual iteration costs and includes loop overhead. -/
theorem iterate (he : Room e) (hn : Know e n)
    (h₀ : Tuple e s (fun i => v i 0) initial)
    (h : Tuple (e.iter n s v) s (fun p => v p.i (p.j+1)) (fun p => τ p.i p.j)) :
    Tuple e s (fun i => v i (n i))
      (fun i => initial i+n i+total (n i) (τ i)) := by
  intro j hj k ρ hp
  obtain ⟨b,C,hb⟩ := init_loop he hn hp h₀
  obtain ⟨c,D,hc⟩ := iter_loop hp h
  refine ⟨b.seq (c.seq (Block.mov k (k+3+j))),C+D+(s+3)+2,?_⟩
  intro i r m hr hv
  obtain ⟨u,gu,hu⟩ := hb _ _ _ hr hv
  obtain ⟨z,gz,hz⟩ := hc i r m u hu
  refine ⟨_,(gu.seq (gz.seq (Goes.mov k (k+3+j)))).le (iter_bill ..),
    hz.saved.put (Nat.le_refl _) _,?_⟩
  rw [put,ite_eq_left rfl,hz.acc j hj]

theorem iterate0 (he : Room e) (hn : Know e n)
    (h₀ : ∀ j<s, Know e (fun i => v i 0 j))
    (h : Tuple (e.iter n s v) s (fun p => v p.i (p.j+1)) (fun p => τ p.i p.j)) :
    Tuple e s (fun i => v i (n i)) (fun i => n i+total (n i) (τ i)) := by
  intro j hj
  apply (iterate (initial:=fun _ => 0) he hn h₀ h j hj).mono
  intro i; simp

theorem iterateFast (he : Room e) (hn : Know e n)
    (h₀ : ∀ j<s, Know e (fun i => v i 0 j))
    (h : ∀ j<s, Know (e.iter n s v) (fun p => v p.i (p.j+1) j)) :
    Tuple e s (fun i => v i (n i)) n := by
  intro j hj
  apply (iterate0 (τ:=fun _ _ => 0) he hn h₀ h j hj).mono
  intro i; simp [total_const]

end RangeMode.AG
