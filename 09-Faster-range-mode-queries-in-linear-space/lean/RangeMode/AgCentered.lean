module

public import RangeMode.AgCenters

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Digits

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n m x y k z : I → Nat} {a : I → Band.Params} {A : I → List Nat}

theorem Cached.atAddress {v : I → Mem} (p : Cached e n v)
    (hx : Addr e x) (hi : ∀ i, x i<n i) : Integer e (fun i => v i (x i)) :=
  (p.reader.atAddr hx).congr (fun i => Fine.reads _ _ _ (hi i))

theorem Cached.pair {v : I → Nat → Tape}
    (p : Cached e (fun i => n i*m i) (fun i => pack (m i) (fun x y => (v i x y : Int))))
    (he : Room e) (hm : Know e m)
    (hx : Know e x) (hi : ∀ i, x i<n i) (hy : Know e y) (hj : ∀ i, y i<m i) :
    Know e (fun i => v i (x i) (y i)) := by
  have hu := (p.atAddress (hx.addr.pair hy.addr hm.addr he)
    (fun i => pair_lt (hi i) (hj i))).pos
  apply hu.congr
  intro i
  rw [pack,pair_fst (hj i),pair_snd (hj i)]; rfl

structure Centered (e : Env I) (a : I → Band.Params) (A : I → List Nat) : Prop
    extends Scoring e a A where
  values : Cached e (fun i => pairCount (a i)) (fun i => centers (a i) (A i))

theorem Centered.pull (p : Centered e a A) (hf : Refines e g f) :
    Centered g (fun i => a (f i)) (fun i => A (f i)) :=
  ⟨p.toScoring.pull hf,p.values.pull hf⟩

theorem Centered.atPair (p : Centered e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Know e (fun i => (a i).core.b.center ((a i).common.P (A i)) (x i) (y i)) :=
  p.values.pair (n:=fun i => (a i).G) (v:=fun i => (a i).core.b.center
    ((a i).common.P (A i))) p.room p.G hx hi hy hj

theorem Centered.cut (p : Centered e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hz : Know e z) :
    Know e (fun i => (a i).core.cut ((a i).common.P (A i)) (x i) (y i) (z i)) :=
  (p.atPair hx hi hy hj).sub hz

theorem edge_window (u v c : Nat) :
    (∃ z<4, u+(c-z)=v) ↔ (u≤v ∧ c-3≤v-u) ∧ v-u≤c := by
  constructor
  · rintro ⟨z,ha,hb⟩; omega
  intro h; exact ⟨c-(v-u),by omega,by omega⟩

theorem Centered.edge (p : Centered e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hk : Know e k) :
    Flag e (fun i => ((a i).core.graph ((a i).common.P (A i))).edge (x i) (y i) (k i)) := by
  have hu := p.quot hx hi hk
  have hv := p.quot hy hj hk
  have hc := p.atPair hx hi hy hj
  apply (((Flag.le p.room hu hv).and (Flag.le p.room (hc.sub p.room.three) (hv.sub hu))).and
    (Flag.le p.room (hv.sub hu) hc)).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Ref.Core.edge_iff,Ref.Core.cut,edge_window]

end RangeMode.AG
