module

public import RangeMode.AgMaskLookup

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

def filterSpace (a : Band.Params) := 2^48*a.W

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {z : ∀ i, Geometry (a i)}
  {n t : I → Nat} {v : I → Mem}

structure IndexedGrid (e : Env I) (a : I → Band.Params) (A : I → List Nat)
    (z : ∀ i, Geometry (a i)) : Prop extends Both e a A z where
  kinds : Know e (fun i => (a i).zone.types)
  low : Cached e (fun i => bucketLength (z i))
    (fun i => bucketTable (z i) (A i) false)
  high : Cached e (fun i => bucketLength (z i))
    (fun i => bucketTable (z i) (A i) true)

theorem IndexedGrid.pull (h : IndexedGrid e a A z) (hf : Refines e g f) :
    IndexedGrid g (fun i => a (f i)) (fun i => A (f i)) (fun i => z (f i)) :=
  ⟨h.toBoth.pull hf,h.kinds.pull hf,h.low.pull hf,h.high.pull hf⟩

theorem IndexedGrid.side (h : IndexedGrid e a A z) (r : Bool) : IndexedSide e a A z r := by
  cases r
  · exact ⟨h.toBoth.side false,h.low⟩
  exact ⟨h.toBoth.side true,h.high⟩

theorem Both.indexed (h : Both e a A z) (ht : ∀ i, (a i).W≤t i) (hn : ∀ i, n i≤t i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      IndexedGrid g (fun i => a (f i)) (fun i => A (f i)) (fun i => z (f i)) →
      Writes g (fun i => n (f i)) (fun i => v (f i)) (fun i => t (f i))
        (fun i => filterSpace (a (f i)))) :
    Writes e n v t (fun i => gridSpace (a i)) := by
  refine (((h.side false).bucketTable).mono ht).usingTable
    (b:=fun i => 2^50*(a i).W) ?_ ?_ (fun i => Nat.le_trans (bucket_space _) (ht i)) hn ?_
  · intro i; unfold gridSpace; have := bucket_space (z i); omega
  · intro i; dsimp [gridSpace]; have := bucket_space (z i); have := Wp (a i); omega
  intro J g f hf hl
  have p := h.pull hf
  refine ((p.side true).bucketTable.mono (fun _ => ht _)).usingTable
    (b:=fun i => filterSpace (a (f i))) ?_ ?_
    (fun _ => Nat.le_trans (bucket_space _) (ht _)) (fun _ => hn _) ?_
  · intro i; dsimp; have := bucket_space (z (f i)); omega
  · intro i; dsimp [filterSpace]; have := bucket_space (z (f i)); have := Wp (a (f i)); omega
  intro K u w hw hh
  apply Writes.pin (((p.pull hw).patterns).mono (fun _ => Nat.le_trans (ZW _) (ht _)))
  intro L q b hb hk
  have hu := hw.trans hb
  exact run (hf.trans hu) ⟨p.pull hu,hk,hl.pull hu,hh.pull hb⟩

end RangeMode.AG
