module

public import RangeMode.AgRepeat

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {n k : Nat}
  {v : I → Tape} {t : I → Nat} {r m ρ : Tape} {i : I}

def Tuple (e : Env I) (n : Nat) (v : I → Tape) (t : I → Nat) : Prop :=
  ∀ j<n, Eval e (fun i => v i j) t

theorem Tuple.generate (h : Tuple e n v t) (hp : Names e.d k ρ) :
    ∃ (b : Block) (C : Nat), ∀ i r m, Ready e i (r ∘ ρ) m → Valid (e.a i).w ⟨0,r,m⟩ →
    ∃ u, Goes (e.a i) b r m u m (C*(t i+1)) ∧ EqTo k u r ∧ Segment u k n (v i) := by
  induction n with
  | zero =>
    exact ⟨.skip,0,fun _ _ _ _ _ => ⟨_,Goes.skip.le (Nat.zero_le _),EqTo.refl _ _,
      fun _ hj => by omega⟩⟩
  | succ n ih =>
    obtain ⟨b,C,go⟩ := ih (fun j hj => h _ (Nat.lt_succ_of_lt hj))
    obtain ⟨c,D,step⟩ := h n (Nat.lt_succ_self _) (k+n) ρ (hp.weaken (Nat.le_add_right _ _))
    refine ⟨b.seq c,C+D,?_⟩
    intro i r m hr hv
    obtain ⟨u,gu,eu,hu⟩ := go _ _ _ hr hv
    obtain ⟨w,gw,ew,hw⟩ := step i u m (hr.extend hp eu) (gu.valid hv)
    rw [Nat.add_mul]
    refine ⟨_,gu.seq gw,(ew.weaken (Nat.le_add_right _ _)).trans eu,?_⟩
    intro j hj
    by_cases he : j=n
    · rw [he]; exact hw
    exact hu.keep ew (Nat.le_refl _) _ (by omega)

def joinVars (d : Nat) (r x : Tape) : Tape := fun j => if j < d then r j else x (j-d)

def Env.more (e : Env I) (n : Nat) (v : I → Tape) : Env I :=
  ⟨e.a,e.d+n,fun i => joinVars e.d (e.r i) (v i),e.m,e.seen⟩

theorem Env.more_refines (e : Env I) (n : Nat) (v : I → Tape) :
    Refines e (e.more n v) id := by
  refine ⟨Nat.le_add_right _ _,fun _ => rfl,fun _ => Nat.le_refl _,fun _ h => h,
    fun _ => EqTo.refl _ _,?_⟩
  intro i r m hr
  refine ⟨?_,hr.mem⟩
  intro j hj
  rw [hr.regs j (Nat.lt_of_lt_of_le hj (Nat.le_add_right ..))]
  exact ite_eq_left hj

theorem Know.more {x : I → Nat} (h : Know e x) (n : Nat) (v : I → Tape) :
    Know (e.more n v) x := h.pull (e.more_refines n v)

theorem Know.field (e : Env I) (n : Nat) (v : I → Tape) {j : Nat} (hj : j<n) :
    Know (e.more n v) (fun i => v i j) := by
  apply (Know.reg (e.more n v) (e.d+j) (Nat.add_lt_add_left hj _)).congr
  intro i
  simp [Env.more,joinVars,show ¬e.d+j<e.d by omega]

def slotNames (d base : Nat) (ρ : Tape) := joinVars d ρ (fun j => base+j)

theorem Names.more {d b : Nat} (h : Names d k ρ) (hk : k≤b) (n : Nat) :
    Names (d+n) (b+n) (slotNames d b ρ) := by
  intro j hj
  unfold slotNames joinVars
  split
  · exact Nat.lt_of_lt_of_le (h j (by assumption)) (by omega)
  dsimp only; omega

theorem Ready.more (h : Ready e i (r ∘ ρ) m) (hv : Segment r k n (v i)) :
    Ready (e.more n v) i (r ∘ slotNames e.d k ρ) m := by
  refine ⟨?_,h.mem⟩
  intro j hj
  change j<e.d+n at hj
  simp only [Function.comp_apply,slotNames,Env.more,joinVars]
  split
  · exact h.regs j (by assumption)
  exact hv _ (by omega)

end RangeMode.AG
