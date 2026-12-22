module

public import RangeMode.AgEnv

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I : Type} {e : Env I} {x y t s : I → Nat} {i : I} {d k : Nat} {u r m ρ : Tape}

theorem Names.weaken (h : Names d k ρ) {j : Nat} (hj : k≤j) : Names d j ρ :=
  fun _ hi => Nat.lt_of_lt_of_le (h _ hi) hj

theorem Names.push (h : Names d k ρ) : Names (d+1) (k+1) (put ρ d k) := by
  intro j hj
  unfold put
  split
  · omega
  exact Nat.lt_succ_of_lt (h j (by omega))

theorem Ready.extend (h : Ready e i (r ∘ ρ) m) (hp : Names e.d k ρ) (hr : EqTo k u r) :
    Ready e i (u ∘ ρ) m :=
  ⟨fun j hj => (hr _ (hp j hj)).trans (h.regs j hj),h.mem⟩

theorem Ready.push (h : Ready e i (r ∘ ρ) m) (hp : Names e.d k ρ)
    (hr : EqTo k u r) (hu : u k=x i) :
    Ready (e.next x) i (u ∘ put ρ e.d k) m := by
  refine ⟨?_,h.mem⟩
  intro j hj
  change j<e.d+1 at hj
  simp only [Function.comp_apply,Env.next,put]
  split
  · exact hu
  exact (h.extend hp hr).regs j (by omega)

theorem Know.lit (n : Nat) (h : ∀ i, n<2^(e.a i).w) : Know e (fun _ => n) := by
  intro k ρ _
  refine ⟨Block.lit k n,1,?_⟩
  intro i r m _ _
  exact ⟨_,Goes.lit k (h i),EqTo.after (Nat.le_refl _) _ _,by simp [put]⟩

theorem Know.zero (e : Env I) : Know e (fun _ => 0) :=
  lit 0 (fun _ => Nat.pow_pos (by decide))

theorem Know.reg (e : Env I) (j : Nat) (hj : j<e.d) : Know e (fun i => e.r i j) := by
  intro k ρ _
  refine ⟨Block.mov k (ρ j),1,?_⟩
  intro i r m hr _
  exact ⟨_,Goes.mov _ _,EqTo.after (Nat.le_refl _) _ _,by rw [put,ite_eq_left rfl]; exact hr.regs j hj⟩

theorem Know.bound (e : Env I) (x : I → Nat) : Know (e.next x) x :=
  (reg (e.next x) e.d (Nat.lt_succ_self _)).congr (fun _ => by simp [Env.next,put])

theorem Eval.bind (hx : Eval e x t) (hy : Eval (e.next x) y s) :
    Eval e y (fun i => t i+s i) := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := hx k ρ hp
  obtain ⟨c,D,hc⟩ := hy (k+1) _ hp.push
  refine ⟨b.seq (c.seq (Block.mov k (k+1))),C+D+1,?_⟩
  intro i r m hr hv
  obtain ⟨u,gu,eu,ux⟩ := hb _ _ _ hr hv
  obtain ⟨v,gv,ev,vy⟩ := hc _ _ _ (hr.push hp eu ux) (gu.valid hv)
  refine ⟨_,(gu.seq (gv.seq (Goes.mov k (k+1)))).le ?_,?_,?_⟩
  · dsimp only
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.mul_le_mul_left C (by omega : t i+1≤t i+s i+1)
    have := Nat.mul_le_mul_left D (by omega : s i+1≤t i+s i+1)
    omega
  · exact ((ev.weaken (Nat.le_succ _)).trans eu).put (Nat.le_refl _) _
  simp [put,vy]

theorem Know.bind (hx : Know e x) (hy : Know (e.next x) y) : Know e y :=
  Eval.bind hx hy

end RangeMode.AG
