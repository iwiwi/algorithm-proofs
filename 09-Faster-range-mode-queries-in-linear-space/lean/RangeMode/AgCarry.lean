module

public import RangeMode.AgExtend

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc)
open Thin

theorem nth_map_range {n i : Nat} (hi : i<n) (f : Nat → Nat) :
    nth ((List.range n).map f) i=f i := by
  rw [nth_in (by simpa using hi),List.getElem_map,List.getElem_range]

theorem nth_last (xs : List Nat) (z : Nat) : nth (xs++[z]) xs.length=z := by
  simp [nth]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a b : I → Acc} {x n : I → Nat} {v : I → List Nat} {m : I → Mem}

theorem RandomList.rangeMap {u : I → Tape} (hn : Know e n) (hu : Instant e u) :
    RandomList e (fun i => (List.range (n i)).map (u i)) := by
  refine ⟨hn.congr (by simp),⟨?_⟩⟩
  intro J g f j hf hj hi
  apply Know.congr (hu.get hf hj)
  exact fun i => (nth_map_range (by simpa using hi i) _).symm

theorem Reader.row (h : Reader e m) (he : Room e) :
    RandomList e (fun i => Sift.readRow (m i)) := by
  apply RandomList.rangeMap (h.nat (Know.zero e))
  exact ⟨fun hf hx => ((h.pull hf).atAddr
    ((he.one.pull hf).capSum hx (he.pull hf))).pos⟩

theorem RandomList.cell (h : RandomList e v) (hx : Know e x) (hi : ∀ i, x i<(v i).length) :
    Know e (fun i => nth (v i) (x i)) := h.2.get (Refines.refl _) hx hi

theorem RandomList.snoc (h : RandomList e v) (he : Room e) (hx : Know e x)
    (hw : Word e (fun i => (v i).length+1)) : RandomList e (fun i => v i++[x i]) := by
  refine ⟨(h.1.add he.one hw).congr (by simp),⟨?_⟩⟩
  intro J g f j hf hj hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  apply Know.casesLE (h.1.pull hf) hj
  · apply ((hx.pull hf).cut _).congr
    intro p; dsimp
    have := hi p.val; have := p.property
    rw [show j p.val=(v (f p.val)).length by omega,nth_last]
  apply ((h.pull hf).pull (g.on_refines _)).cell (hj.cut _) (fun p => p.property) |>.congr
  intro p; dsimp; unfold nth; rw [List.getElem?_append_left p.property]

structure Carry (e : Env I) (a : I → Acc) : Prop where
  full : RandomList e (fun i => (a i).full)
  last : Know e (fun i => (a i).last)

theorem Carry.pull (h : Carry e a) (hf : Refines e g f) :
    Carry g (fun j => a (f j)) := ⟨h.full.pull hf,h.last.pull hf⟩

theorem Carry.finish (h : Carry e a) (he : Room e)
    (hw : Word e (fun i => (a i).finish.length)) :
    RandomList e (fun i => (a i).finish) :=
  h.full.snoc he h.last (fun i => by dsimp; rw [←finish_len]; exact hw i)

theorem Reader.carry (h : Reader e m) (he : Room e) :
    Carry e (fun i => Acc.fetch (m i)) := by
  refine ⟨?_,h.nat (Know.zero e)⟩
  apply RandomList.rangeMap (h.nat he.one)
  exact ⟨fun hf hx => ((h.pull hf).atAddr
    ((he.two.pull hf).capSum hx (he.pull hf))).pos⟩

theorem blank_emit (he : Room e) (hx : Know e x) :
    Emit e (fun i => [x i]) (fun _ => 0) := by
  have h : RandomList e (fun i => [x i]) := by
    refine ⟨he.one,⟨?_⟩⟩
    intro J g f j hf _ hi
    apply (hx.pull hf).congr
    intro i
    have := hi i
    simp only [List.length_cons,List.length_nil] at this
    simp [nth,show j i=0 by omega]
  exact Emit.atTime (h.emit he he.width) 3 (fun _ => Nat.le_refl _)

end RangeMode.AG
