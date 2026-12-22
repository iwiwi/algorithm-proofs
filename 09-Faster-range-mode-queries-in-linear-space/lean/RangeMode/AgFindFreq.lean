module

public import RangeMode.AgPathSearch

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder

theorem seek_parts (p : Ladder.Span) (m : Mem) (x y : Nat) :
    let v := p.seek m x y
    v.val.left = (if v.val.freq=0 then x else p.hi x) ∧
    v.val.right = (if v.val.freq=0 then x else p.z.read m (x/p.u+1) v.val.freq*p.u) := by
  simp only [Ladder.Span.seek]
  split
  · split
    · exact ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

variable {I : Type} {e : Env I} {p : I → Ladder.Span}
  {m : I → Mem} {x y u v : I → Nat} {A : I → List Nat}

theorem Addr.zeroIf (hz : Know e u) (hx : Addr e x) (hy : Addr e y) :
    Addr e (fun i => if u i=0 then x i else y i) := by
  apply Know.congr (hz.eqIf (Know.zero _) hx hy)
  intro i; dsimp only; split <;> rfl

theorem findFreq (h : PathStats e (fun i => (p i).z)) (hu : Know e (fun i => (p i).u))
    (hm : Reader e m) (hx : Know e x) (hy : Know e y)
    (ha : ∀ i, Agrees (p i).z.lc (m i) ((p i).z.table (A i)))
    (hi : ∀ i, x i < (p i).Q) (hj : ∀ i, y i < (p i).Q) :
    Eval e (fun i => ((p i).seek (m i) (x i) (y i)).val.freq)
      (fun i => (p i).z.h+1) := by
  have hh := (hx.div hu).add h.room.one (h.size.le fun i => Ladder.Span.covers (hi i))
  have hb := hy.div hu
  apply Eval.casesLE hb hh
  · apply ((Know.zero _).eval _).congr
    intro i
    rw [Ladder.Span.seek,ite_eq_right (Nat.not_lt.mpr i.property)]
  let P := fun i => x i/(p i).u+1<y i/(p i).u
  have hc := h.pull (e.on_refines (Subtype.val : Subtype P → I))
  have hk (i : Subtype P) := Ladder.Span.covers (p:=p i.val) (hj i.val)
  apply (hc.capped (hm.cut P) (hh.cut P) (hb.cut P) (fun _ => ha _)
    (fun i => Nat.lt_trans i.property (hk i)) hk).congr
  intro i
  rw [Ladder.Span.seek,ite_eq_left i.property]
  dsimp only
  split
  · assumption
  rfl

end RangeMode.AG
