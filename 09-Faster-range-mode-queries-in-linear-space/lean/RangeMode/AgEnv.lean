module

public import RangeMode.AgAtoms

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- A family of possible calls. The index type can include proofs about
the inputs. Only the first d registers and the visible memory prefix are
specified. Code must run uniformly for every completion. -/
structure Env (I : Type) where
  a : I → Arena
  d : Nat
  r : I → Tape
  m : I → Tape
  seen : I → Nat

variable {I J K : Type}

structure Ready (e : Env I) (i : I) (r m : Tape) : Prop where
  regs : EqTo e.d r (e.r i)
  mem : EqTo (e.seen i) m (e.m i)

def Names (d k : Nat) (ρ : Tape) := ∀ j<d, ρ j<k

/-- A pure register result. More registers may be used after k. All memory
is returned unchanged. The code, its temporary registers and the overhead
constant are fixed before the varying input is supplied. -/
def Eval (e : Env I) (x t : I → Nat) : Prop :=
  ∀ k ρ, Names e.d k ρ → ∃ (b : Block) (C : Nat), ∀ i r m,
    Ready e i (r ∘ ρ) m → Valid (e.a i).w ⟨0,r,m⟩ → ∃ u, Goes (e.a i) b r m u m (C*(t i+1)) ∧ EqTo k u r ∧ u k=x i

def Know (e : Env I) (x : I → Nat) : Prop := Eval e x (fun _ => 0)

def Word (e : Env I) (x : I → Nat) : Prop := ∀ i, x i<2^(e.a i).w

def Env.on (e : Env I) (f : J → I) : Env J :=
  ⟨fun j => e.a (f j),e.d,fun j => e.r (f j),fun j => e.m (f j),fun j => e.seen (f j)⟩

def Env.cut (e : Env I) (P : I → Prop) : Env (Subtype P) := e.on Subtype.val

/-- An extra protected input register. -/
def Env.next (e : Env I) (x : I → Nat) : Env I :=
  ⟨e.a,e.d+1,fun i => put (e.r i) e.d (x i),e.m,e.seen⟩

structure Refines (e : Env I) (g : Env J) (f : J → I) : Prop where
  size : e.d≤g.d
  same : ∀ j, g.a j = e.a (f j)
  seen : ∀ j, e.seen (f j) ≤ g.seen j
  top : ∀ j, e.seen (f j)≤(e.a (f j)).hi → g.seen j≤(g.a j).hi
  mem : ∀ j, EqTo (e.seen (f j)) (g.m j) (e.m (f j))
  ready : ∀ j r m, Ready g j r m → Ready e (f j) r m

variable {e : Env I} {g : Env J} {l : Env K} {f : J → I} {u : K → J}
  {x y t s : I → Nat}

theorem Refines.trans (h : Refines e g f) (k : Refines g l u) :
    Refines e l (fun i => f (u i)) :=
  ⟨Nat.le_trans h.size k.size,fun j => (k.same j).trans (h.same _),
    fun j => Nat.le_trans (h.seen _) (k.seen j),
    fun j h' => k.top j (h.top _ h'),
    fun j => ((k.mem j).weaken (h.seen _)).trans (h.mem _),
    fun j r m hv => h.ready _ _ _ (k.ready j r m hv)⟩

theorem Env.on_refines (e : Env I) (f : J → I) : Refines e (e.on f) f :=
  ⟨Nat.le_refl _,fun _ => rfl,fun _ => Nat.le_refl _,fun _ h => h,fun _ => EqTo.refl _ _,fun _ _ _ h => ⟨h.regs,h.mem⟩⟩

theorem Env.next_refines (e : Env I) (x : I → Nat) : Refines e (e.next x) id := by
  refine ⟨Nat.le_succ _,fun _ => rfl,fun _ => Nat.le_refl _,fun _ h => h,fun _ => EqTo.refl _ _,?_⟩
  intro i r m h
  exact ⟨(h.regs.weaken (Nat.le_succ _)).trans (EqTo.after (Nat.le_refl _) _ _),h.mem⟩

theorem Eval.pull (h : Eval e x t) (hf : Refines e g f) :
    Eval g (fun j => x (f j)) (fun j => t (f j)) := by
  intro k ρ hk
  obtain ⟨b,C,hb⟩ := h k ρ (fun _ hj => hk _ (Nat.lt_of_lt_of_le hj hf.size))
  refine ⟨b,C,?_⟩
  intro j r m hv
  rw [hf.same]
  exact hb _ r m (hf.ready j _ m hv)

theorem Know.pull (h : Know e x) (hf : Refines e g f) : Know g (fun j => x (f j)) :=
  Eval.pull h hf

theorem Eval.cut (h : Eval e x t) (P : I → Prop) :
    Eval (e.cut P) (fun j => x j.val) (fun j => t j.val) :=
  h.pull (e.on_refines _)

theorem Know.cut (h : Know e x) (P : I → Prop) : Know (e.cut P) (fun j => x j.val) :=
  Eval.cut h P

theorem Eval.next (h : Eval e x t) (y : I → Nat) : Eval (e.next y) x t :=
  h.pull (e.next_refines y)

theorem Know.next (h : Know e x) (y : I → Nat) : Know (e.next y) x :=
  Eval.next h y

theorem Eval.congr (h : Eval e x t) (he : ∀ i, x i = y i) : Eval e y t :=
  funext he ▸ h

theorem Know.congr (h : Know e x) (he : ∀ i, x i = y i) : Know e y :=
  Eval.congr h he

theorem Eval.atTime (h : Eval e x t) (D : Nat) (ht : ∀ i, t i+1≤D*(s i+1)) :
    Eval e x s := by
  intro k ρ hk
  obtain ⟨b,C,hb⟩ := h k ρ hk
  refine ⟨b,C*D,?_⟩
  intro i r m hr hv
  obtain ⟨v,gv,eq,hv'⟩ := hb i r m hr hv
  exact ⟨v,gv.le (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (ht i)),eq,hv'⟩

theorem Eval.mono (h : Eval e x t) (ht : ∀ i, t i≤s i) : Eval e x s :=
  h.atTime 1 (by intro i; rw [Nat.one_mul]; exact Nat.succ_le_succ (ht _))

theorem Know.eval (h : Know e x) (t : I → Nat) : Eval e x t :=
  Eval.mono h (fun _ => Nat.zero_le _)

end RangeMode.AG
