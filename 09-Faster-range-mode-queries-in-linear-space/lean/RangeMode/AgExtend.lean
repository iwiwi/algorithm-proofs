module

public import RangeMode.AgEmission

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc)
open Probe

theorem finish_len (a : Acc) : a.finish.length=a.full.length+1 := by
  simp [Acc.finish]

theorem join_len (a b : Acc) : (a.join b).finish.length=a.full.length+b.finish.length := by
  simp [Acc.finish,Acc.join]

def accMem {I : Type} (u : I → Tape) (d : I → Nat) (a : I → Acc) :=
  fun i => spill (u i) (d i) (recode (a i).finish)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {d n t s : I → Nat} {a b c : I → Acc} {u : I → Tape}

structure Extend (e : Env I) (a b : I → Acc) (t : I → Nat) : Prop where
  grow : ∀ i, (a i).finish.length≤(b i).finish.length
  run : ∀ {J : Type} {g : Env J} {f : J → I} {d : J → Nat} {u : J → Tape},
    Refines e (g.showing d) f → Pad g d (fun i => (b (f i)).finish.length+1) →
    g.m=accMem u d (fun i => a (f i)) →
    Act g (accMem u d (fun i => b (f i))) (fun i => t (f i))

theorem Extend.pull (h : Extend e a b t) (hf : Refines e g f) :
    Extend g (fun i => a (f i)) (fun i => b (f i)) (fun i => t (f i)) :=
  ⟨fun _ => h.grow _,fun hg => h.run (hf.trans hg)⟩

theorem Extend.mono (h : Extend e a b t) (hs : ∀ i, t i ≤ s i) :
    Extend e a b s :=
  ⟨h.grow,fun hf hp hu => (h.run hf hp hu).mono (fun _ => hs _)⟩

theorem Extend.congr (h : Extend e a b t) (he : ∀ i, b i=c i) :
    Extend e a c t := (funext he : b=c) ▸ h

theorem accMem_invariant (h : e.m=accMem u d a) (b : I → Acc) :
    ∀ i, EqTo (d i) (accMem u d b i) (e.m i) := by
  rw [h]
  intro i j hj
  exact (spill_prefix (Nat.le_refl _) j hj).trans (spill_prefix (Nat.le_refl _) j hj).symm

theorem Extend.seq (h : Extend e a b t) (k : Extend e b c s) :
    Extend e a c (fun i => t i + s i) := by
  refine ⟨fun i => Nat.le_trans (h.grow i) (k.grow i),?_⟩
  intro J g f d u hf hp hu
  have ha := h.run hf (hp.shrink (fun i => Nat.succ_le_succ (k.grow (f i)))) hu
  have hh := accMem_invariant hu (fun i => b (f i))
  exact ha.seq (k.run (hf.trans (g.hold hh)) (hp.safe hh) rfl)

theorem Extend.after (h : Extend e a b t)
    (ha : Emit e (fun i => (a i).finish) s) :
    Emit e (fun i => (b i).finish) (fun i => s i + t i) := by
  intro J g f d hf hp
  have hg := ha hf (hp.shrink (fun i => Nat.succ_le_succ (h.grow (f i))))
  have hh : ∀ i, EqTo (d i) (accMem g.m d (fun i => a (f i)) i) (g.m i) :=
    fun _ => spill_prefix (Nat.le_refl _)
  exact hg.seq (h.run (hf.trans (g.hold hh)) (hp.safe hh) rfl)

theorem accMem_stored (h : Pad e d (fun i => (a i).finish.length+1))
    (he : e.m=accMem u d a) : Stored e d (fun i => (a i).finish) := by
  refine ⟨h.room,h.base.pull h.fixed,h.fit,?_⟩
  intro i j hj; rw [he]; exact spill_take hj

theorem Extend.times {a : I → Nat → Acc} {τ : I → Tape} (hn : Know e n)
    (step : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Extend g (fun i => a (f i) (j i)) (fun i => a (f i) (j i+1))
        (fun i => τ (f i) (j i))) :
    Extend e (fun i => a i 0) (fun i => a i (n i))
      (fun i => n i+total (n i) (τ i)) := by
  have hstep := step (e.iter_refines n 0 (fun _ _ _ => 0)) (Know.index _ _ _ _) Iter.lt
  have hg : ∀ i j k, j≤k → k≤n i → (a i j).finish.length ≤ (a i k).finish.length := by
    intro i j k hj
    induction hj with
    | refl => exact fun _ => Nat.le_refl _
    | step hj ih =>
      intro hk
      exact Nat.le_trans (ih (by omega)) (hstep.grow ⟨i,_,hk⟩)
  refine ⟨fun i => hg i 0 _ (Nat.zero_le _) (Nat.le_refl _),?_⟩
  intro J g f d u hf hp hu
  let m := fun i k => spill (u i) (d i) (recode (a (f i) k).finish)
  let l := fun i => n (f i)
  let r := g.stage l m
  let x := fun p : Iter l => d p.i
  apply Act.times (v:=m) (τ:=fun i => τ (f i)) hp.room ((hn.pull hf).pull hp.fixed)
    (fun i j _ => congrFun (congrFun hu i) j)
  have ht := (g.stage_refines l m hp.visible hp.room.mem (fun i j _ => by
    rw [hu]
    exact fun b hb => (spill_prefix (Nat.le_refl _) b hb).trans
      (spill_prefix (Nat.le_refl _) b hb).symm)).visible (n:=d) (fun i => Nat.le_refl _)
  have hj : Know (r.showing x) Iter.j :=
    Know.bound (((g.on (Iter.i : Iter l → J)).replace (fun p => m p.i p.j)).showing x) _
  have hv := step (hf.trans ht) hj Iter.lt
  refine hv.run (g:=r) (d:=x) (u:=fun p => u p.i) (Refines.refl _) ?_ rfl
  refine ⟨hp.room.stage l m,hp.base.pull ht,fun p => hp.low p.i,?_⟩
  intro p
  exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ
    (hg (f p.i) (p.j+1) _ p.lt (Nat.le_refl _))) _) (hp.fit p.i)

end RangeMode.AG
