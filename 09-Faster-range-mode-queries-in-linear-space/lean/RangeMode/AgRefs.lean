module

public import RangeMode.AgHistory

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n m x y k t : I → Nat} {a : I → Band.Params} {A : I → List Nat}
  {b c : I → Bool}

theorem Flag.atTime (h : Flag e b) (t : I → Nat) : Test e b t :=
  Know.eval h t

theorem Test.bit (h : Test e b t) : Eval e (fun i => Probe.bit (b i)) t := h

theorem Test.and (hb : Test e b t) (hc : Test e c t) :
    Test e (fun i => b i && c i) t :=
  hb.bit.afterPair hc.bit (fun _ h k => Flag.and (b:=b) (c:=c) h k)

theorem Test.or (hb : Test e b t) (hc : Test e c t) :
    Test e (fun i => b i || c i) t :=
  hb.bit.afterPair hc.bit (fun _ h k => Flag.or (b:=b) (c:=c) h k)

theorem Test.neg (hb : Test e b t) (he : Room e) : Test e (fun i => !(b i)) t :=
  hb.bit.letVal (fun hf h => Know.eval (Flag.neg (b:=b) h (he.pull hf)) _)

theorem Test.pull (h : Test e b t) (hf : Refines e g f) :
    Test g (fun i => b (f i)) (fun i => t (f i)) := h.bit.pull hf

theorem Test.mono (h : Test e b t) (ht : ∀ i, t i≤n i) : Test e b n := h.bit.mono ht

theorem Test.congr (h : Test e b t) (he : ∀ i, b i=c i) : Test e c t := funext he ▸ h

def net (a : Band.Params) (A : List Nat) := a.core.graph (a.common.P A)

structure Refs (e : Env I) (a : I → Band.Params) (A : I → List Nat) (depth : I → Nat) : Prop
    extends Centered e a A where
  count : Know e depth
  ref : Access e depth (fun i => (net (a i) (A i)).ref) (fun _ => 0)

theorem Refs.pull (p : Refs e a A n) (hf : Refines e g f) :
    Refs g (fun i => a (f i)) (fun i => A (f i)) (fun i => n (f i)) :=
  ⟨p.toCentered.pull hf,p.count.pull hf,p.ref.pull hf⟩

theorem Refs.linkEdge (p : Refs e a A n) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<n i) (hk : Know e k) :
    Flag e (fun i => (net (a i) (A i)).edge (x i) ((net (a i) (A i)).ref (y i)) (k i)) :=
  p.edge hx hi (p.ref.get (Refines.refl e) hy hj)
    (fun _ => (Ref.Graph.ref_ok _ _).1) hk

theorem Refs.free (p : Refs e a A n) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hk : Know e k) :
    Test e (fun i => (net (a i) (A i)).free (n i) (x i) (k i)) n := by
  let B i l := (net (a i) (A i)).free l (x i) (k i)
  apply (sweep (a:=fun i j => bit (B i j)) (t:=fun _ => 0) p.room p.count p.room.one _).mono
    (fun _ => Nat.le_of_eq (Nat.mul_one _))
  intro J l u j hu hj hl hb
  have hh := p.pull hu
  have hc := hh.linkEdge (hx.pull hu) (fun _ => hi _) hj hl (hk.pull hu)
  exact Flag.and (b:=fun i => B (u i) (j i)) hb (hc.neg hh.room)

theorem Refs.pairHit (p : Refs e a A n) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hk : Know e k) :
    Test e (fun i => (net (a i) (A i)).free (n i) (x i) (k i) &&
      (net (a i) (A i)).edge (x i) (y i) (k i)) n :=
  (p.free hx hi hk).and ((p.edge hx hi hy hj hk).atTime _)

end RangeMode.AG
