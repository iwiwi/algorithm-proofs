module
public import Two.Frontier.Newborn

@[expose] public section

variable {δ γ : Nat}
namespace Two.Machine
open Cell Keys Change Duo

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m n k : I → Nat} {f : I → Nat → Cell}

def rollLoop (D : Context I) (n m : I → Nat) (st : I → Nat → Cell) : Loop D (Round n) where
  root r := r.i
  initial i := ⟨i,0,Nat.zero_le _⟩
  same _ := rfl
  state r := pair (num r.j) (st r.i r.j)
  potential r := (n r.i-r.j+1)*m r.i
  bill r := m r.i

def roll (w : Word δ D (fun i => n i)) (v : Poly D n) (le : δ ≤ γ)
    (st : I → Nat → Cell) (init : Work γ D m (fun i => st i 0))
    (step : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {j : J → Nat}, (∀ t, j t<n (e t)) → Word δ E (fun t => j t) →
        Fast γ E (fun t => st (e t) (j t)) →
          Work γ E (fun t => m (e t)) (fun t => st (e t) (j t+1))) :
    Work (γ+1) D m (fun i => st i (n i)) := by
  let L := rollLoop D n m st
  let nxt := fun r : Round n => pair (num (r.j+1 : Nat)) (st r.i (r.j+1))
  let out := fun r : Round n => if r.j < n r.i then more (D.input r.i) (nxt r) else stop (st r.i r.j)
  have a := Access.loop L
  have r : Word δ L.ctx (fun t => t.j) :=
    ⟨L.stateFast.left,Short.nat ((v.atCtx a).mono Round.le)⟩
  apply Work.spend (e:=Budget.scale (m:=m) (v.add (.const D 1)))
  apply L.run (out:=out)
  · have z := fun i => Nat.le_mul_of_pos_left (m i) (Nat.succ_pos (n i))
    exact (((Word.int D 0).read.weaken init.pos).both init).weaken z
  · intro i; exact Nat.le_refl _
  · apply ((r.ltNat (w.atCtx a)).raiseTo γ le).choose
    · intro J E e k h
      have u := step (a.comp k) (j:=fun j => (e j).j) h (r.atCtx k) (L.stateFast.right.atCtx k)
      have z := u.pos
      exact (((Word.int _ 1).read.weaken z).both (((L.base.atCtx k).weaken z).both
        ((((r.atCtx k).succ.read.raiseTo γ le).weaken z).both u))).eq
          (fun j => (ite_eq_left (h j)).symm)
    · intro J E e k h
      exact (((L.stateFast.right.atCtx k).weaken (fun j => init.pos (e j).i)).stop).eq
        (fun j => (ite_eq_right (h j)).symm)
  · intro t
    unfold out
    split
    next l =>
      right
      refine ⟨⟨t.i,t.j+1,l⟩,rfl,rfl,?_⟩
      simp only [L,rollLoop]
      rw [Nat.add_comm (m t.i),←Nat.succ_mul]
      apply Nat.mul_le_mul_right
      omega
    next l =>
      have q := Nat.le_antisymm t.le (Nat.le_of_not_gt l)
      exact .inl ⟨by simp only [L,rollLoop,q],Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩

def rack (f : Nat → Cell) : Nat → Cell
  | 0 => pair (f 0) .nil
  | n+1 => pair (f (n+1)) (rack f n)

def loadRack (h : Fast δ D (fun i => rack (f i) (n i))) (w : Word δ D (fun i => n i))
    (v : Poly D n) (a : Word δ D (fun i => k i)) (l : ∀ i, k i ≤ n i) :
    Fast (δ+1) D (fun i => f i (k i)) := by
  have y := w.natSub a
  let st := fun i j => rack (f i) (n i-j)
  have z : Fast (δ+1) D (fun i => rack (f i) (k i)) := by
    have g := forNat y st h (by
      intro J E e r u t b c
      have x (j : J) : n (e j)-u j=n (e j)-(u j+1)+1 := by have := t j; omega
      simp only [st,x,rack] at c
      exact c.right)
    exact (g.fast ((v.mono (fun i => Nat.sub_le (n i) (k i))).add (.const _ _))).eq
      (fun i => by simp only [st,Nat.sub_sub_self (l i)])
  let g := fun i => if k i = 0 then Cell.nil else rack (f i) (k i-1)
  exact (z.eq (b:=fun i => pair (f i (k i)) (g i))
    (by intro i; dsimp only [g]; cases k i <;> simp [rack])).left

def Fetch (δ γ : Nat) (D : Context I) (n : I → Nat) (f : I → Nat → Cell) :=
  ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e → ∀ {j : J → Nat},
    Word δ E (fun i => j i) → (∀ i, j i ≤ n (e i)) → Fast γ E (fun i => f (e i) (j i))

def Fetch.atCtx (h : Fetch δ γ D n f) (r : Access E D e) :
    Fetch δ γ E (fun j => n (e j)) (fun j => f (e j)) := fun u => h (r.comp u)

def Fetch.rack (h : Fast δ D (fun i => Machine.rack (f i) (n i)))
    (w : Word δ D (fun i => n i)) (v : Poly D n) : Fetch δ (δ+1) D n f :=
  fun e _ a l => loadRack (h.atCtx e) (w.atCtx e) (v.atCtx e) a l

def fillRack (w : Word δ D (fun i => n i)) (v : Poly D n) (le : δ ≤ γ)
    (start : Work γ D m (fun i => f i 0))
    (entry : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e → ∀ {j : J → Nat},
      Word δ E (fun i => j i) → (∀ i, 1 ≤ j i) → (∀ i, j i ≤ n (e i)) →
      Work γ E (fun i => m (e i)) (fun i => f (e i) (j i))) :
    Work (γ+1) D m (fun i => rack (f i) (n i)) := by
  apply roll w v le (fun i => rack (f i)) (start.both ((Fast.nil _).weaken start.pos))
  intro J E e k j l y z
  exact (entry k y.succ (fun _ => Nat.succ_pos _) l).both
    (z.weaken (fun _ => start.pos _))

end Two.Machine
