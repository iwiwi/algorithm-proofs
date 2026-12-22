module
public import Planar.SLimits

@[expose] public section

namespace Planar.SCPU.Ctx
open QFast QSettle QCircuit Cell

variable {I : Type} {G : Ctx I} {T V E : I → Type}
  {e : ∀ i, V i → Nat} {g : ∀ i, T i → Nat} {d : ∀ i, T i → V i → V i → Nat}
  {P : ∀ i, Problem (V i) (E i)} {R : ∀ i, List (Rect (T i) (V i))}
  {s : ∀ i, V i} {δ : ∀ i, V i → Nat} {W B k n t : I → Nat}
  {X L : ∀ i, List (V i)} {r : ∀ i, Labels (V i)}

structure Job (G : Ctx I) {T V E : I → Type}
    (g : ∀ i, T i → Nat) (e : ∀ i, V i → Nat)
    (R : ∀ i, List (Rect (T i) (V i))) (d : ∀ i, T i → V i → V i → Nat)
    (P : ∀ i, Problem (V i) (E i)) (t : I → Nat) : Prop where
  tags : G.Codes g
  codes : G.Codes e
  inj : ∀ i x y, e i x = e i y → x = y
  plot : G.Plot g e R t
  prices : G.Entries g e R d
  covers : ∀ i, Rect.Cover (d i) (R i) (Arc (P i))

theorem Job.search (p : G.Job g e R d P t) (work : G.Count t)
    (src : G.Idx (fun i => e i (s i))) (start : ∀ i, Starts (P i) (s i) (δ i))
    (idx : ∀ i, Index (V i) (n i)) (seeds : ∀ i, Seeds (P i) (L i) (r i))
    (raw : G.Paid (fun i => seq (Rect.seedCode (e i) (r i)) (L i)) t)
    (len : G.Bound (fun i => (L i).length) t)
    (small : ∀ i v, v ∈ L i → (r i v).getD 0 ≤ B i) (cost : G.Count B)
    (limit : ∀ i v, (P i).active v → δ i v ≤ W i) (fee : G.Count W)
    (list : ∀ i, (X i).Nodup) (mem : ∀ i x, x ∈ X i ↔ (P i).active x)
    (cap : ∀ i, (X i).length ≤ k i) (h : G.Idx k) (u : G.Bound k t) :
    G.Paid (fun i => sparse (e i) (fun x => nat (δ i x)) (X i)) t := by
  let D := fun i => (L i).length+Rect.volume (R i)+k i+t i
  have low : G.Bound t D := Bound.le G (fun i => Nat.le_add_left ..)
  have hi : G.Bound D t := ((len.add p.plot.dim).add u).add (Bound.self G t)
  have q := solve p.tags p.codes src p.prices (p.plot.write.weaken low) (raw.weaken low)
    (hi.count work) (fun i => Nat.le_add_right ..) small cost idx p.inj h fee start
    p.covers seeds list mem cap limit
  exact q.weaken hi

theorem Job.single (p : G.Job g e R d P t) (work : G.Count t)
    (src : G.Idx (fun i => e i (s i))) (start : ∀ i, Starts (P i) (s i) (δ i))
    (idx : ∀ i, Index (V i) (n i)) (seeds : ∀ i, Seeds (P i) [s i] (fun _ => some 0))
    (limit : ∀ i v, (P i).active v → δ i v ≤ W i) (fee : G.Count W)
    (list : ∀ i, (X i).Nodup) (mem : ∀ i x, x ∈ X i ↔ (P i).active x)
    (cap : ∀ i, (X i).length ≤ k i) (h : G.Idx k) (u : G.Bound k t) :
    G.Paid (fun i => sparse (e i) (fun x => nat (δ i x)) (X i)) t := by
  apply p.search (s:=s) (L:=fun i => [s i]) (r:=fun _ _ => some 0)
    work src start idx seeds _ (Bound.constant (Small.const _ 1))
    (fun _ _ _ => Nat.le_refl 0) (Count.const _ 0) limit fee list mem cap h u
  exact ((src.1.pair (Idx.const _ 0).1).pair G.null).paid _

end Planar.SCPU.Ctx
