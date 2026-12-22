module

public import RangeMode.AgOccurrence

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder

def visibleKeys (p : Base) (A : List Nat) := min p.d (leaders A).length

theorem visible_some {p : Base} {A : List Nat} {k : Nat} (h : k<visibleKeys p A) :
    (p.keys A)[k]?=some (Positions.key A (nth (leaders A) k)) := by
  unfold visibleKeys at h
  have hh : k < (leaders A).length := by omega
  rw [Base.keys,List.getElem?_take_of_lt (show k<p.d by omega),←leaders_order,
    List.getElem?_map,List.getElem?_eq_getElem hh,nth_in hh]
  rfl

theorem visible_none {p : Base} {A : List Nat} {k : Nat} (h : visibleKeys p A≤k) :
    (p.keys A)[k]?=none := by
  apply List.getElem?_eq_none
  rw [Base.keys,List.length_take,←leaders_order,List.length_map]; unfold visibleKeys at h; omega

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {A : I → List Nat} {a : I → Band.Params} {k x y : I → Nat}

structure Palette (e : Env I) (a : I → Band.Params) (A : I → List Nat) : Prop extends Dataset e a A where
  sorted : RandomList e (fun i => leaders (A i))

theorem Palette.pull (p : Palette e a A) (hf : Refines e g f) :
    Palette g (fun i => a (f i)) (fun i => A (f i)) :=
  ⟨p.toDataset.pull hf,p.sorted.pull hf⟩

theorem Palette.limit (p : Palette e a A) :
    Know e (fun i => visibleKeys (a i).common.p (A i)) :=
  (p.d.congr (fun i => (a i).eq_d.symm)).min p.sorted.1

theorem Palette.lookup (p : Palette e a A) (hk : Know e k)
    (hi : ∀ i, k i<visibleKeys (a i).common.p (A i)) :
    Know e (fun i => nth (leaders (A i)) (k i)) :=
  p.sorted.cell hk (fun i => Nat.lt_of_lt_of_le (hi i) (Nat.min_le_right ..))

theorem leader_lt {p : Base} {A : List Nat} {k : Nat} (h : k<visibleKeys p A) :
    nth (leaders A) k<A.length := by
  have hh := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
  rw [nth_in hh]; exact leaders_bound (List.getElem_mem _)

theorem Palette.byRank (p : Palette e a A) (hk : Know e k) :
    Know e (fun i => (a i).common.p.key (A i) (k i)) := by
  apply p.limit.casesLE hk
  · exact (Know.zero _).congr (fun i => by
      rw [Base.key,visible_none i.property]; rfl)
  let h := p.pull (e.on_refines (Subtype.val (p:=fun i =>
    k i<visibleKeys (a i).common.p (A i))))
  apply (h.key (h.lookup (hk.cut _) (fun i => i.property)) (fun i => leader_lt i.property)).congr
  intro i; rw [Base.key,visible_some i.property]; rfl

theorem Palette.writeKeys (p : Palette e a A) (s : I → Nat) :
    Writes e (fun i => (a i).common.p.d) (fun i => (a i).common.p.keyMem (A i))
      (fun i => (a i).common.p.d) s :=
  Writes.constant (p.d.congr (fun i => (a i).eq_d.symm))
    (r:=fun i => (a i).common.p.key (A i)) ⟨fun hf hj _ => (p.pull hf).byRank hj⟩

theorem Palette.entry (p : Palette e a A) (hk : Know e k) (hx : Know e x) :
    Eval e (fun i => Packed.entry ((a i).common.p.keys (A i)) ((A i).take (x i)) (k i))
      (fun i => (a i).L+1) := by
  apply Eval.casesLE p.limit hk
  · apply ((Know.zero _).eval _).congr
    intro i; rw [Packed.entry,visible_none i.property]
  let h := p.pull (e.on_refines (Subtype.val (p:=fun i =>
    k i<visibleKeys (a i).common.p (A i))))
  apply (h.prefixCount (h.lookup (hk.cut _) (fun i => i.property))
    (fun i => leader_lt i.property) (hx.cut _)).congr
  intro i; rw [Packed.entry,visible_some i.property]

end RangeMode.AG
