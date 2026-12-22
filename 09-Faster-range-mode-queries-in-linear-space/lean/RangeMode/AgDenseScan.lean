module

public import RangeMode.AgDenseRead

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params} {m : I → Mem}
  {x y c d t : I → Nat} {A : I → List Nat}

def voteAt (a : Band.Params) (A : List Nat) (m : Mem) (x y c d : Nat) :=
  Dense.value a.core (a.common.P A) (Dense.read a.core m)
    (view m (Dense.fieldWords a.core)) x y c d

def selectAt (a : Band.Params) (A : List Nat) (m : Mem) (x y c : Nat) :=
  Directory.champion (voteAt a A m x y c) a.groups

def costAt (a : Band.Params) (t : Nat) := a.groups*(1+t)+a.E

def keyAt (a : Band.Params) (A : List Nat) (m : Mem) (x y c : Nat) :=
  (Dense.candidate a.core (a.common.P A) (Dense.read a.core m)
    (view m (Dense.fieldWords a.core)) x y c).val

structure Probes (e : Env I) (a : I → Band.Params) (A : I → List Nat) (m : I → Mem)
    (x y t : I → Nat) : Prop where
  one : ∀ {J : Type} {g : Env J} {f : J → I} {c d : J → Nat}, Refines e g f →
    Know g c → Know g d → (∀ i, c i<Dense.classes (a (f i)).core) →
    (∀ i, d i<(a (f i)).groups) →
    Eval g (fun i => voteAt (a (f i)) (A (f i)) (m (f i)) (x (f i)) (y (f i))
      (c i) (d i)) (fun i => t (f i))

theorem Probes.pull (h : Probes e a A m x y t) (hf : Refines e g f) :
    Probes g (fun j => a (f j)) (fun j => A (f j)) (fun j => m (f j))
      (fun j => x (f j)) (fun j => y (f j)) (fun j => t (f j)) :=
  ⟨fun h' => h.one (hf.trans h')⟩

theorem Probes.select (h : Probes e a A m x y t) (s : Scalars e a) (hc : Know e c)
    (hu : ∀ i, c i<Dense.classes (a i).core) :
    Eval e (fun i => selectAt (a i) (A i) (m i) (x i) (y i) (c i))
      (fun i => (a i).groups*(1+t i)) := by
  have ht : Each e (fun i => (a i).groups)
      (fun i => voteAt (a i) (A i) (m i) (x i) (y i) (c i))
      (fun i _ => t i) :=
    ⟨fun hf hd => h.one hf (hc.pull hf) hd (fun _ => hu _)⟩
  exact ht.maximum s.room s.groups (fun i => Dense.gp (a i).core)

theorem Probes.rank (h : Probes e a A m x y t) (s : Scalars e a) (p : Indexing e a A)
    (hm : Reader e m) (hx : Know e x) (hy : Know e y) (hc : Know e c)
    (hu : ∀ i, c i<Dense.classes (a i).core) :
    Eval e (fun i => keyAt (a i) (A i) (m i) (x i) (y i) (c i))
      (fun i => costAt (a i) (t i)) := by
  let d := fun i => selectAt (a i) (A i) (m i) (x i) (y i) (c i)
  apply (h.select s hc hu).bind (s:=fun i => (a i).E)
  let hf := e.next_refines d
  exact Instant.select (val:=fun i => score ((a i).common.P (A i)) (x i) (y i)) ((s.pull hf).which (hm.next d) (hc.next d) (hy.next d) (Know.bound e d))
    (s.room.pull hf) (s.E.next d) (fun i => (a i).core.b.he)
    ((p.pull hf).scorer (hx.next d) (hy.next d))

def denseBill (a : Band.Params) (t : Nat) := Dense.classes a.core*(1+costAt a t)

theorem Probes.scan (h : Probes e a A m x y t) (s : Scalars e a) (p : Indexing e a A)
    (hm : Reader e m) (hx : Know e x) (hy : Know e y) :
    Eval e (fun i => (Dense.query (a i).core ((a i).common.P (A i)) (m i) (x i) (y i)).val)
      (fun i => denseBill (a i) (t i)) := by
  have items : Each e (fun i => Dense.classes (a i).core)
      (fun i => keyAt (a i) (A i) (m i) (x i) (y i))
      (fun i _ => costAt (a i) (t i)) :=
    ⟨fun hf hc hu => (h.pull hf).rank (s.pull hf) (p.pull hf) (hm.pull hf)
      (hx.pull hf) (hy.pull hf) hc hu⟩
  exact items.uniform s.room s.classes (fun i => Dense.cp (a i).core) (p.scorer hx hy)

end RangeMode.AG
