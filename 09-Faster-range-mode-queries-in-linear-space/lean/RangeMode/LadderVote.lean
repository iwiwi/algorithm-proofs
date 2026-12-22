module

public import RangeMode.LadderRapid

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Base

def run (p : Base) (P : Prefixes) (menus : Mem) (i j : Nat) (init : Work Nat) :=
  let f := score P i j
  let x := Packed.contest f (p.b.menuGet p.B menus i) init p.B
  let y := Packed.contest f (p.b.menuGet p.B menus j) x p.B
  Work.charge (4096*p.B) y

theorem run_spec {p : Base} {A : List Nat} {i j : Nat} {mem : Mem} {init : Work Nat}
    (hm : Agrees (p.b.p.G*p.B) mem (p.menus (p.matrix A))) (hij : i ≤ j) (hj : j < p.b.Q)
    (hi : init.val < p.b.Q) :
    let v := p.run (p.matrix A) mem i j init
    v.time = init.time+5120*p.B ∧ v.val < p.b.Q ∧
    ∀ k < p.d, (p.b.good (p.matrix A) i j k → score (p.matrix A) i j k ≤ score (p.matrix A) i j init.val) →
      score (p.matrix A) i j k ≤ score (p.matrix A) i j v.val := by
  obtain ⟨hL,cL⟩ := menu_correct hm (Nat.lt_of_le_of_lt hij hj)
  obtain ⟨hR,cR⟩ := menu_correct hm hj
  let f := score (p.matrix A) i j
  have eq : ∀ k < p.b.Q, f k = f k := fun _ _ => rfl
  obtain ⟨hl,h₁,h₂,t₁⟩ := contest_spec eq hi hL
  obtain ⟨hr,h₃,h₄,t₂⟩ := contest_spec eq hl hR
  refine ⟨?_,hr,?_⟩
  · dsimp only [run,Work.charge]; rw [t₂,t₁]; omega
  · intro k hk hs
    cases e₁ : p.b.active (p.matrix A) (p.b.anchor i) k with
    | false =>
      obtain ⟨r,h,he⟩ := cL k hk e₁
      rw [← he]
      exact Nat.le_trans (h₂ r h) h₃
    | true =>
      cases e₂ : p.b.active (p.matrix A) (p.b.anchor j) k with
      | false =>
        obtain ⟨r,h,he⟩ := cR k hk e₂
        rw [← he]; exact h₄ r h
      | true =>
        exact Nat.le_trans (hs (Bool.and_eq_true_iff.mpr ⟨e₁,e₂⟩)) (Nat.le_trans h₁ h₃)

def vote (p : Base) (g : Subset.Grid) (P : Prefixes) (K : Keys)
    (menus mem : Mem) (i j : Nat) : Work Best :=
  let v := p.run P menus i j (g.query P mem i j)
  ⟨⟨K v.val,score P i j v.val⟩,1024+v.time⟩

def voteTime (p : Base) (g : Subset.Grid) := 1024+g.p.queryTime+5120*p.B

def coversBlock (p : Base) (g : Subset.Grid) (A : List Nat) (i j x : Nat) :=
  let b := g.home (g.p.slot i j)
  0 < mass A p.B (b*g.u) ((b+1)*g.u) x

structure Wins (p : Base) (g : Subset.Grid) (A : List Nat) (i j : Nat)
    (v : Work Best) : Prop where
  time : v.time ≤ p.voteTime g
  fits : Fits (mass A p.B i j) v.val
  exact : A.length < g.s.U*high A p.B i j →
    ∀ x, mass A p.B i j x = high A p.B i j → p.coversBlock g A i j x →
      high A p.B i j ≤ v.val.freq

theorem vote_ok {p : Base} {g : Subset.Grid} {A : List Nat}
    {i j : Nat} {mem m : Mem} (h : p.Pairing g)
    (he : p.b.Enabled) (hn : A.length < p.b.Q*p.B) (hij : i ≤ j) (hj : j < p.b.Q)
    (hm : Agrees (p.b.p.G*p.B) mem (p.menus (p.matrix A)))
    (hw : Agrees g.words m (g.write (p.matrix A))) :
    p.Wins g A i j (p.vote g (p.matrix A) (p.key A) mem m i j) := by
  obtain ⟨ht,hx,hy⟩ := Subset.Grid.query_ok
    (by rw [h.frame]; exact he) (h.ready hn) hij (by rw [h.frame]; exact hj) hw
  rw [h.frame] at hx hy
  obtain ⟨hr,_,hh⟩ := run_spec hm hij hj hx
  refine ⟨?_,p.fits A hij _,?_⟩
  · dsimp only [vote,voteTime]; omega
  · intro hb x hxf hc
    obtain ⟨k,hk,hh',hf,hu⟩ := chosen hij hxf h.cut hb
    apply Nat.le_trans (Nat.le_of_eq hf.symm)
    apply hh _ (Nat.lt_of_lt_of_le hk h.cut)
    intro hg; apply hy _ hk _ hg hu
    dsimp only [Subset.Grid.select,Subset.Grid.active]
    rw [hh' _ _ (Nat.mul_le_mul_right _ (Nat.le_succ _)),decide_eq_true_eq]
    exact hc

end Base

end RangeMode.Ladder
