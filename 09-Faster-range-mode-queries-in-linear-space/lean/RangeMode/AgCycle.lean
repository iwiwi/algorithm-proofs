module

public import RangeMode.AgWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def Env.stage {I : Type} (e : Env I) (n : I → Nat) (v : I → Nat → Tape) : Env (Iter n) :=
  ((e.on Iter.i).replace (fun p : Iter n => v p.i p.j)).next Iter.j

def Env.bare {I : Type} (e : Env I) : Env I := e.showing (fun _ => 0)

variable {I : Type} {e : Env I} {n : I → Nat} {v : I → Nat → Tape}
  {i : I} {k j : Nat} {r m ρ u y : Tape} {τ : I → Nat → Nat}

theorem Env.stage_refines (e : Env I) (n : I → Nat) (v : I → Nat → Tape)
    {l : I → Nat} (hl : ∀ i, l i ≤ e.seen i) (hh : ∀ i, e.seen i ≤ (e.a i).hi)
    (hu : ∀ i j, j<n i → EqTo (l i) (v i j) (e.m i)) :
    Refines (e.showing l) (e.stage n v) Iter.i := by
  let base := e.on (Iter.i : Iter n → I)
  let m := fun p : Iter n => v p.i p.j
  have ht := base.keep (n:=fun p => l p.i) (v:=m) (fun p => hl p.i)
    (fun p => hh p.i) (fun p => hu _ _ p.lt)
  exact ((e.showing l).on_refines Iter.i).trans (ht.trans (Env.next_refines _ _))

theorem Room.replace (h : Room e) (x : I → Tape) : Room (e.replace x) :=
  ⟨h.width,h.mem,h.high⟩

theorem Room.stage (h : Room e) (n : I → Nat) (v : I → Nat → Tape) :
    Room (e.stage n v) := ⟨fun p => h.width p.i,fun p => h.mem p.i,fun p => h.high p.i⟩

theorem Know.counter (e : Env I) (n : I → Nat) (v : I → Nat → Tape) :
    Know (e.stage n v) Iter.j := Know.bound _ _

structure Cycle {I : Type} (e : Env I) (n : I → Nat) (v : I → Nat → Tape) (i : I)
    (k : Nat) (ρ r m : Tape) (j : Nat) (u y : Tape) : Prop where
  saved : EqTo k u r
  mem : y=overlay (e.seen i) (v i j) m
  limit : u k=n i
  one : u (k+1)=1
  index : u (k+2)=j
  src : EqTo e.d (u ∘ ρ) (e.r i)
  legal : Valid (e.a i).w ⟨0,u,y⟩

theorem Cycle.ready (h : Cycle e n v i k ρ r m j u y) (hp : Names e.d k ρ) (hj : j<n i) :
    Ready (e.stage n v) ⟨i,j,hj⟩ (u ∘ put ρ e.d (k+2)) y := by
  let g := (e.on Iter.i).replace (fun p : Iter n => v p.i p.j)
  have hv : Ready g ⟨i,j,hj⟩ (u ∘ ρ) y := ⟨h.src,by rw [h.mem]; exact overlay_first _ _ _⟩
  exact hv.push (hp.weaken (by omega : k ≤ k+2)) (EqTo.refl _ _) h.index

theorem Cycle.next (h : Cycle e n v i k ρ r m j u y) (hp : Names e.d k ρ) (hj : j<n i)
    {b : Block} {z : Tape} {t : Nat}
    (go : Goes (e.a i) b u y z (overlay (e.seen i) (v i (j+1)) y) t)
    (eq : EqTo (k+2+1) z u) :
    u (k+2)<u k ∧ ∃ q w,
      Goes (e.a i) (b.seq (Block.bin (k+2) .add (k+2) (k+1))) u y q w (t+1) ∧
      Cycle e n v i k ρ r m (j+1) q w := by
  have hl : j+1<2^(e.a i).w :=
    Nat.lt_of_le_of_lt hj (by rw [←h.limit]; exact h.legal.1 k)
  have hv : Op.apply .add (e.a i).w (z (k+2)) (z (k+1)) = j+1 := by
    rw [eq _ (by omega),eq _ (by omega),h.one,h.index]
    exact Nat.mod_eq_of_lt hl
  have hg := go.seq (Goes.bin_eq (k+2) .add (k+2) (k+1) hv)
  let q := put z (k+2) (j+1)
  have qu : EqTo (k+2) q u := (eq.weaken (by omega)).put (Nat.le_refl _) _
  have qr := qu.weaken (by omega : k≤k+2)
  refine ⟨by rw [h.index,h.limit]; exact hj,q,_,hg,qr.trans h.saved,?_,
    (qu k (by omega)).trans h.limit,(qu (k+1) (by omega)).trans h.one,
    by simp [q,put],?_,hg.valid h.legal⟩
  · rw [h.mem,overlay_twice]
  exact fun d hd => (qr _ (hp d hd)).trans (h.src d hd)

theorem Act.times (he : Room e) (hn : Know e n)
    (start : ∀ i, EqTo (e.seen i) (e.m i) (v i 0))
    (step : Act (e.stage n v) (fun p => v p.i (p.j+1)) (fun p => τ p.i p.j)) :
    Act e (fun i => v i (n i)) (fun i => n i+total (n i) (τ i)) := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := init_loop (initial:=fun _ => 0) (s:=0) (v:=v)
    he hn hp (fun j hj => by omega)
  obtain ⟨c,D,hc⟩ := step (k+2+1) _ (hp.weaken (by omega : k≤k+2)).push
  let body := c.seq (Block.bin (k+2) .add (k+2) (k+1))
  refine ⟨b.seq (Block.loop (k+2) k body),C+D+3+2,?_⟩
  intro i r m hr hv
  obtain ⟨u,gu,hu⟩ := hb _ _ _ hr hv
  have h₀ : Cycle e n v i k ρ r m 0 u m :=
    ⟨hu.saved,(overlay_eq (hr.mem.trans (start i))).symm,hu.limit,hu.one,
      hu.index,hu.src.regs,hu.legal⟩
  have hs : ∀ j<n i, ∀ w y, Cycle e n v i k ρ r m j w y → w (k+2)<w k ∧
      ∃ z z', Goes (e.a i) body w y z z' (D*(τ i j+1)+1) ∧
        Cycle e n v i k ρ r m (j+1) z z' := by
    intro j hj w y hw
    obtain ⟨z,gz,ez⟩ := hc ⟨i,j,hj⟩ w y (hw.ready hp hj) hw.legal
    exact hw.next hp hj gz ez
  obtain ⟨z,y,gz,hz⟩ := Goes.times h₀ (fun _ _ h => by rw [h.index,h.limit]; exact Nat.le_refl _) hs
  rw [hz.mem] at gz
  refine ⟨z,(gu.seq gz).le ?_,hz.saved⟩
  have := iter_bill C D 0 (n i) 0 (τ i)
  simp only [Nat.zero_add,Nat.add_zero] at this
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) this

end RangeMode.AG
