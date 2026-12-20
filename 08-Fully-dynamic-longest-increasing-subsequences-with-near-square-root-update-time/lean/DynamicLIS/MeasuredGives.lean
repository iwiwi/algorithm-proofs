module

public import DynamicLIS.MeasuredTree

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Measured
open Machine
open Rope (Ratio levels)
variable {K T : Type} [LT K] [DecidableLT K] {M : Schema K T}
  {xs ys : List T} {p q e : Value K} {a b i j W t u v : Nat}
  {self f g c mix : Code}

/-- Machine execution and its representation invariant. -/
def Gives (M : Schema K T) (W : Nat) (self f : Code) (e : Value K)
    (a : Nat) (xs : List T) (t : Nat) :=
  ∃ p,Runs W self f e p t ∧ Node M a xs p

def Produces (M : Schema K T) (W : Nat) (self f : Code) (e : Value K)
    (xs : List T) (t : Nat) := ∃ a,Gives M W self f e a xs t

theorem Gives.of_run (h : Runs W self f e p t) (hp : Node M a xs p) :
    Gives M W self f e a xs t := ⟨_,h,hp⟩

theorem Gives.weaken (h : Gives M W self f e a xs t) (ht : t≤u) :
    Gives M W self f e a xs u := by
  obtain ⟨_,hf,hp⟩ := h
  exact .of_run (hf.weaken ht) hp

theorem Gives.seq (h : Gives M W self f p a xs t) (hp : Runs W self g e p v) :
    Gives M W self (.thenDo g f) e a xs (v+t+2) := by
  obtain ⟨_,hf,hp'⟩ := h
  exact .of_run (hp.seq hf) hp'

def combine (mix f g : Code) := Code.thenDo (.pair f g) (link mix)

theorem Gives.combine (hx : Gives M W self f e a xs t) (hy : Gives M W self g e b ys v)
    (m : Mixer M W mix u) (hr : Ratio a b) (hv : M.valid (xs++ys))
    (hw : (xs++ys).length ≤ W) :
    Gives M W self (Measured.combine mix f g) e (a+b) (xs++ys) (t+v+3+(u+100)+2) := by
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  exact ⟨_,(hp.pair hq).seq (m.link hx hy hr hv hw),.fork hx hy hr⟩

theorem Gives.yes {P : Prop} [Decidable P] (hg : Gives M W self g e a xs v)
    (hf : Runs W self f e (.ofBool (decide P)) t) (h : P) :
    Gives M W self (.branch f g c) e a xs (t+v+2) := by
  rw [decide_eq_true h] at hf
  obtain ⟨p,hp,hn⟩ := hg
  exact .of_run (hf.hit hp) hn

theorem Gives.no {P : Prop} [Decidable P] (hg : Gives M W self g e a xs v)
    (hf : Runs W self f e (.ofBool (decide P)) t) (h : ¬P) :
    Gives M W self (.branch f c g) e a xs (t+v+2) := by
  rw [decide_eq_false h] at hf
  obtain ⟨p,hp,hn⟩ := hg
  exact .of_run (hf.miss hp) hn

theorem Gives.weight (h : Gives M W self f e a xs t) :
    Runs W self (wt f) e (.nat a) (t+6) := by
  obtain ⟨_,hf,hp⟩ := h
  exact hp.weight hf

theorem Gives.children (h : Gives M W self f e a xs t) (ha : 1<a) :
    ∃ l r us vs, Gives M W self (lc f) e l us (t+6) ∧
      Gives M W self (rc f) e r vs (t+6) ∧ Ratio l r ∧ a=l+r ∧ xs=us++vs := by
  obtain ⟨p,hp,hx⟩ := h
  obtain ⟨_,_,_,_,_,_,hl,hr,hs,rfl,rfl,rfl⟩ := hx.children ha
  exact ⟨_,_,_,_,.of_run hp.getR.getL hl,.of_run hp.getR.getR hr,hs,rfl,rfl⟩

theorem Gives.count (h : Gives M W self f e a xs t) : a≤xs.length := by
  obtain ⟨_,_,hn⟩ := h
  exact hn.count

def small (f g : Code) := Code.lt (wt f) (.sum (wt g) (wt g))
def heavy (f g : Code) := Code.lt (.sum (wt g) (.sum (wt g) (wt g))) (wt f)

theorem Gives.small (hx : Gives M W self f e a xs t) (hy : Gives M W self g e b ys v)
    (hw : 2*b≤W) (hp : 0<W) :
    Runs W self (Measured.small f g) e (.ofBool (decide (a<2*b))) (t+2*v+30) := by
  have h := hx.weight.lt (hy.weight.sum hy.weight (by omega)) hp
  rw [show b+b=2*b by omega] at h
  exact h.weaken (by omega)

theorem Gives.heavy (hx : Gives M W self f e a xs t) (hy : Gives M W self g e b ys v)
    (hw : 3*b≤W) (hp : 0<W) :
    Runs W self (Measured.heavy f g) e (.ofBool (decide (3*b<a))) (t+3*v+42) := by
  have h := (hy.weight.sum (hy.weight.sum hy.weight (by omega)) (by omega)).lt hx.weight hp
  rw [show b+(b+b)=3*b by omega] at h
  exact h.weaken (by omega)

end DynamicLIS.Measured
