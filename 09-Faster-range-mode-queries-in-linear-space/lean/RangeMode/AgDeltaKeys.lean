module

public import RangeMode.AgStableRanks

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def differences (a : Band.Params) (A : List Nat) (u h : Nat) :=
  Dense.delta a.core (a.common.P A) u h

theorem narrow_sub {a : Band.Params} {x y : Nat} (hx : x≤a.N) (hy : y≤a.N) :
    narrow a ((x:Int)-(y:Int)) := by unfold narrow; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {u h k t n m b z : I → Nat} {x : I → Int} {v g : I → Mem}

theorem Scalars.biased (p : Scalars e a) (hx : RingEval e x t)
    (hi : ∀ i, narrow (a i) (x i)) :
    Eval e (fun i => bias (a i) (x i)) t := by
  have hc : RingKnow e (fun i => 4*((a i).N : Int)) :=
    (p.timesN 4 (by decide)).residueNat.congr (fun _ => by simp)
  apply (hx.add (hc.eval _)).natural
  · intro i; have hh := hi i; unfold narrow at hh; omega
  apply p.broad
  intro i
  have hh := hi i; unfold narrow at hh; omega

theorem Values.sort (p : Values e n v (fun _ => 0)) (s : Scalars e a)
    (hn : Know e n) (hp : ∀ i, 0<n i) (hs : ∀ i, n i≤(a i).N)
    (hk : ∀ i j, narrow (a i) (v i j))
    (ht : ∀ i, n i*(a i).Z^2≤t i) (hm : ∀ i, m i≤t i)
    (hz : ∀ i, 4*n i+1+b i≤z i)
    (run : ∀ {J : Type} {g' : Env J} {f : J → I}, Refines e g' f →
      Ordered g' (fun i => a (f i)) (fun i => n (f i)) (fun i j => bias (a (f i)) (v (f i) j)) →
      Writes g' (fun i => m (f i)) (fun i => g (f i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e m g t z := by
  have hu : Access e n (fun i j => bias (a i) (v i j)) (fun _ => 0) :=
    ⟨fun hf hx hi => (s.pull hf).biased (p.get hf hx hi) (fun _ => hk _ _)⟩
  exact hu.sort s hn hp hs (fun i j _ => Nat.lt_of_le_of_lt
    (Nat.le_trans (bias_ok (hk i j)) (by omega : 8*(a i).N≤10*(a i).N)) (tenN _)) ht hm hz run

theorem Scoring.diffNarrow (p : Scoring e a A) (i : I) (u h k : Nat) :
    narrow (a i) (differences (a i) (A i) u h k) :=
  narrow_sub (p.quotBound i _ _) (p.quotBound i _ _)

theorem Survey.delta (p : Survey e a A) (hu : Know e u) (hi : ∀ i, u i<(a i).Z)
    (hh : Know e h) (hl : ∀ i, h i<(a i).G) :
    Values e (fun i => (a i).d) (fun i => differences (a i) (A i) (u i) (h i))
      (fun _ => 0) := by
  constructor
  intro J g f k hf hk _
  have b := p.pull hf
  have hr := p.ref.get hf (hu.pull hf) (fun _ => hi _)
  exact (b.quot (hh.pull hf) (fun _ => hl _) hk).residueNat.sub
    (b.quot hr (fun _ => (Ref.Graph.ref_ok _ _).1) hk).residueNat

end RangeMode.AG
