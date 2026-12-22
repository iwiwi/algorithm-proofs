module

public import RangeMode.AgLink

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc Pass)
open Thin Probe

variable {I : Type} {e : Env I} {p : I → Pass}
  {m l r : I → Mem} {v : I → Rows} {n j : I → Nat}

theorem Link.both (h : Link e p m l r) (hw : Word e (fun i => 2*n i))
    (hv : Shelf e (fun i => 2*n i) v) (hj : Know e j) (hj' : ∀ i, j i<n i)
    (hi : ∀ i g, g<2*n i → ∀ c∈v i g, c<(p i).p.size) :
    let b := fun i => (p i).both (m i) (l i) (r i) (v i) (j i)
    Emit e (fun i => (b i).val) (fun i => (b i).time+(b i).val.length) := by
  have ha : ∀ i, 2*j i<2*n i := fun i => by have := hj' i; omega
  have hb : ∀ i, 2*j i+1<2*n i := fun i => by have := hj' i; omega
  have x := h.room.two.mul hj (hw.le (fun i => Nat.le_of_lt (ha i)))
  have y := x.add h.room.one (hw.le (fun i => Nat.le_of_lt (hb i)))
  have left := h.scan (Know.zero e) x (hv.row (Refines.refl _) x ha)
    (fun i => hi i _ (ha i)) (fun i => Acc.blank (p i).q)
  have right := h.scan h.room.one y (hv.row (Refines.refl _) y hb)
    (fun i => hi i _ (hb i)) (fun i => ((p i).scan (m i) (l i) (r i) 0
      (2*j i) (v i (2*j i)) (Acc.blank (p i).q)).val)
  have hh := right.after (left.after (blank_emit h.room h.blank))
  apply hh.mono
  intro i
  have hg := right.grow i
  simp only [id_eq,finish_len] at hg
  dsimp only
  rw [Pass.both_time]
  simp only [Pass.both,finish_len,id_eq,Acc.blank,List.length_nil]
  simp only [Acc.blank] at hg
  omega

theorem Link.advance (h : Link e p m l r) (hn : Know e n)
    (hw : Word e (fun i => 2*n i)) (hv : Shelf e (fun i => 2*n i) v)
    (hi : ∀ i g, g<2*n i → ∀ c∈v i g, c<(p i).p.size) :
    let b := fun i => (p i).advance (n i) (m i) (l i) (r i) (v i)
    Emit e (fun i => bundle (n i) (b i).val)
      (fun i => (b i).time+Sift.used (n i) (b i).val) := by
  let s := fun i j =>
    let b := (p i).both (m i) (l i) (r i) (v i) j
    b.time+b.val.length
  apply Emit.mono (Emit.independent (s:=s) hn ?_)
  · intro i
    dsimp only [s,Pass.advance,Sift.used,Sift.amount]
    rw [total_add]; omega
  intro J g f j hf hj hj'
  exact (h.pull hf).both (n:=fun i => n (f i))
    (fun i => by rw [hf.same]; exact hw _) (hv.pull hf) hj hj' (fun _ => hi _)

end RangeMode.AG
