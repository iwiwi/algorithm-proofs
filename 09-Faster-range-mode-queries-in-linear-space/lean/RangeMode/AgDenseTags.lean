module

public import RangeMode.AgDeltaTables

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Digits Probe Thin

def denseTags (a : Band.Params) (A : List Nat) :=
  pack a.core.b.p.D (fun g k => (Dense.tagOf a.core (a.common.P A) g k : Int))

def tagChoice (a : Band.Params) (A : List Nat) (g k : Nat) :=
  a.core.choice (a.common.P A) g k

theorem tagChoice_lt (a : Band.Params) (A : List Nat) (g k : Nat) :
    tagChoice a A g k<a.Z := (Directory.champion_spec a.zp _).1

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat} {x k : I → Nat}

theorem Survey.chosen (p : Survey e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hk : Know e k) :
    Eval e (fun i => tagChoice (a i) (A i) (x i) (k i)) (fun i => (a i).Z) := by
  have he : Access e (fun i => (a i).Z)
      (fun i j => bit ((net (a i) (A i)).edge (x i) ((net (a i) (A i)).ref j) (k i)))
      (fun _ => 0) :=
    ⟨fun hf hj hl => (p.pull hf).linkEdge (hx.pull hf) (fun _ => hi _) hj hl (hk.pull hf)⟩
  exact (he.argmax p.room p.Z (fun _ => Band.Params.zp _)).mono
    (fun _ => Nat.le_of_eq (Nat.mul_one _))

theorem Survey.tag (p : Survey e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hk : Know e k) :
    Eval e (fun i => Dense.tagOf (a i).core ((a i).common.P (A i)) (x i) (k i))
      (fun i => (a i).Z) := by
  apply (Survey.chosen p hx hi hk).letVal
  intro g hf hc
  have b := p.pull hf
  have hv := p.ref.get hf hc (fun i => tagChoice_lt (a i) (A i) (x i) (k i))
  have hh i : (a i).core.ref ((a i).common.P (A i)) (tagChoice (a i) (A i) (x i) (k i))
      <(a i).G := (Ref.Graph.ref_ok _ _).1
  have ht := b.atPair (hx.pull hf) hi hv hh
  have hz := ht.sub ((b.quot hv hh (hk.pull hf)).sub (b.quot (hx.pull hf) hi (hk.pull hf)))
  have h₄ := b.lit 4 (by decide)
  have hZ := b.Z.mul h₄ (b.broad (fun i => by have := ZN (a i); simp only [id]; omega))
  have hw : Word g (fun i => Digits.pair 4 (tagChoice (a i) (A i) (x i) (k i))
      ((a i).core.shift ((a i).common.P (A i)) (x i) (k i))) := by
    apply b.broad
    intro i
    have hy := center_bound (a i) (link_small (p.link i)) (x i)
      ((a i).core.ref ((a i).common.P (A i)) (tagChoice (a i) (A i) (x i) (k i)))
    have hu := tagChoice_lt (a i) (A i) (x i) (k i)
    have := ZN (a i)
    simp only [Digits.pair,Ref.Core.shift,tagChoice,id] at *
    omega
  have hr := (hc.addr.pair hz.addr h₄.addr b.room).know hw
  exact (b.free (hx.pull hf) hi (hk.pull hf)).choose hZ hr

theorem Survey.tags (p : Survey e a A) :
    Writes e (fun i => (a i).G*(a i).core.b.p.D) (fun i => denseTags (a i) (A i))
      (fun i => (a i).W) (fun i => 5*(a i).d) := by
  have ht (b : Band.Params) : b.G*steps b.d b.Z≤b.W := by
    rw [steps,←Nat.mul_assoc]
    exact Nat.le_trans (scale_by b (Nat.le_refl _) (Nat.le_of_eq (Nat.pow_one _).symm))
      (gd_budget b (by decide))
  apply Writes.mono _ (fun i => ht (a i))
  apply Writes.times (t:=fun i => steps (a i).d (a i).Z) p.G
    (fun i => Nat.mul_pos (a i).dp (Nat.succ_pos _))
  intro J g f x hf hx hi
  apply Writes.resize _ (fun _ => (frameD _).symm)
  apply Writes.nat (p.d.pull hf)
  constructor
  intro K l m k hm hk _
  exact Survey.tag (p.pull (hf.trans hm)) (hx.pull hm) (fun _ => hi _) hk

theorem map_methods (a : Band.Params) (A : List Nat) :
    deltaRows a A true=(Dense.describe a.core (a.common.P A)).position ∧
    deltaRows a A false=(Dense.describe a.core (a.common.P A)).key := by
  simp only [Dense.describe,frameD]
  exact ⟨rfl,rfl⟩

theorem Survey.fields (p : Survey e a A) :
    Writes e (fun i => Dense.fieldWords (a i).core) (fun i => denseFields (a i) (A i))
      (fun i => (a i).W) (fun i => 5*(a i).d) := by
  have hm := Survey.maps p true
  have hn := Survey.maps p false
  simp only [fun i => (map_methods (a i) (A i)).1] at hm
  simp only [fun i => (map_methods (a i) (A i)).2] at hn
  exact (Survey.tags p).join (hm.join hn)

end RangeMode.AG
