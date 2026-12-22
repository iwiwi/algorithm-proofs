module

public import RangeMode.AgGather

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Tensor Thin

def locateCost (k t : Nat) := steps k (steps (k+1) t)

def renderRate (k t a : Nat) := t+locateCost k t+a

def renderCost (k V t a : Nat) :=
  steps (k+1) (steps V (steps (k+1) (renderRate k t a)))

def renderWords (k V : Nat) := (k+1)*V

def render (w V : Nat) (s : List Stage) (m : Mem) :=
  stack w V (post s) (gather s m)

theorem render_le (k V t a : Nat) : renderWords k V ≤ renderCost k V t a :=
  Nat.mul_le_mul_left _ (Nat.le_trans (steps_ge _ _) (Nat.le_succ _))

variable {I : Type} {e : Env I} {t n a k d V l : I → Nat}
  {S : I → List Stage} {P : Nat} {v : I → VectorI}

theorem Region.size {m : I → Nat} (h : Region e l d n) (he : ∀ i, m i=n i) :
    Region e l d m := funext he ▸ h

theorem Act.equal {x y : I → RAM.Tape} (h : Act e x t) (he : ∀ i, x i=y i) :
    Act e y t := funext he ▸ h

theorem Axes.mono {L : I → List Axis} (h : Axes e L P t) (ht : ∀ i, t i≤n i) :
    Axes e L P n := ⟨h.list.mono ht,h.good,h.small,h.width,h.length⟩

theorem Region.render (b : Region e l d (fun i => renderWords (k i) (V i)))
    (h : Stages (e.showing l) S P t) (hV : Know (e.showing l) V)
    (hl : ∀ i, (S i).length=k i) (hn : ∀ i, src (post (S i))≤V i)
    (hv : Values (e.showing l) (fun i => dst (prep (S i))) v a) :
    Act e (fill e d (fun i => renderWords (k i) (V i))
      (fun i => AG.render (e.a i).w (V i) (S i) (v i)))
      (fun i => renderCost (k i) (V i) (t i) (a i)) := by
  let R := fun i => renderRate (k i) (t i) (a i)
  have hs := h.axes.mono (n:=R) (fun _ => Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  have hw : Word e (fun i => (post (S i)).length+1) := by
    intro i; simp only [post,List.length_map]; exact h.length i
  have ht := (h.gather hv).mono (y:=fun i => turn (post (S i)) (R i)) (fun i => by
    apply Nat.le_trans _ (turn_ge ..)
    simp only [wireTime,turn,post,List.length_map,hl,R,renderRate,locateCost]; omega)
  have he (i) : stackSize (V i) (post (S i))=renderWords (k i) (V i) := by
    simp [stackSize,renderWords,post,hl]
  apply (((b.size he).tensor hs hV hw hn ht).mono _).equal
  · intro i; unfold fill; dsimp only; rw [he]; rfl
  intro i
  simp [stackTime,turn,post,hl,R,renderCost]

theorem Buffer.render (b : Buffer e d (fun i => renderWords (k i) (V i))
    (fun i => AG.render (e.a i).w (V i) (S i) (v i)))
    (h : Stages e S P t) (hV : Know e V)
    (hl : ∀ i, (S i).length=k i) (hn : ∀ i, src (post (S i))≤V i) (a : I → Nat) :
    Values e (fun i => dst (post (S i)))
      (fun i => (readAndRun (S i) (a i) (v i)).val) (fun _ => 0) := by
  have he (i) : stackSize (V i) (post (S i))=renderWords (k i) (V i) := by
    simp [stackSize,renderWords,post,hl]
  exact (b.cast he).tensor (L:=fun i => post (S i))
    (v:=fun i => gather (S i) (v i)) h.axes hV hn

end RangeMode.AG
