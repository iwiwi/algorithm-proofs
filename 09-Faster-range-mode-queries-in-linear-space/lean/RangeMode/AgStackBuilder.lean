module

public import RangeMode.AgScoring

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Sweep Ladder

theorem append_assoc (i j : Nat) (u v w : Mem) :
    Thin.append (i+j) (Thin.append i u v) w=Thin.append i u (Thin.append j v w) := by
  funext b
  unfold Thin.append
  by_cases h : b<i
  · rw [ite_eq_left (show b<i+j by omega),ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h,Nat.sub_sub]
  split <;> split <;> first | rfl | omega

def layerSize (a : Band.Params) (A : List Nat) (j : Nat) :=
  (a.level j).words A

def layerData (a : Band.Params) (A : List Nat) (j : Nat) :=
  (a.level j).image A

def buildSpace (a : Band.Params) := 2^58*a.W
def layerCost (a : Band.Params) (τ : Tape) := a.u+1+total (a.u+1) τ

def BuildsLayers (τ : Band.Params → Tape) :=
  ∀ {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat} {j : I → Nat},
    Scoring e a A → Know e j → (∀ i, j i≤(a i).u) →
    Writes e (fun i => layerSize (a i) (A i) (j i))
      (fun i => layerData (a i) (A i) (j i)) (fun i => τ (a i) (j i))
      (fun i => buildSpace (a i))

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {τ : Band.Params → Tape}

theorem Scoring.layers (p : Scoring e a A) (h : BuildsLayers τ) :
    Writes e (fun i => (a i).stack.volume (A i)) (fun i => (a i).stack.write (A i))
      (fun i => layerCost (a i) (τ (a i))) (fun i => buildSpace (a i)) := by
  have hn := (p.r.sub p.v).add p.room.one (p.nat (fun i => Nat.le_trans (a i).many
    (Nat.le_trans (a i).tiny (ZN _))))
  have hh : Pieces e (fun i => (a i).u+1) (fun i => layerSize (a i) (A i))
      (fun i => layerData (a i) (A i)) (fun i => τ (a i)) (fun i => buildSpace (a i)) :=
    fun _ _ _ _ hf hj hi => h (p.pull hf) hj (fun i => Nat.le_of_lt_succ (hi i))
  exact hh.assemble hn

def constructCost (a : Band.Params) (τ : Tape) := near a 10+layerCost a τ

theorem Scoring.build (p : Scoring e a A) (h : BuildsLayers τ) :
    Writes e (fun i => Fine.cells (a i).board (A i)) (fun i => bandImage (a i) (A i))
      (fun i => constructCost (a i) (τ (a i))) (fun i => buildSpace (a i)) := by
  have hc := (p.index.copy p.room (fun i => buildSpace (a i))).mono
    (u:=fun i => near (a i) 10) (fun i => Nat.le_trans (full_index (p.link i)) (Nat.le_trans
      (Nat.mul_le_mul_right _ (by decide : 16≤8192)) (near_big _)))
  apply ((hc.append (p.layers h)).resize (fun _ => Nat.add_assoc ..)).congr
  intro i
  change Agrees _ (Thin.append (_+_) (Thin.append _ _ _) _) _
  rw [append_assoc]
  unfold bandImage
  have he : (a i).board.Q=(a i).Q := (a i).eq_q
  dsimp only; rw [he]
  exact fun _ _ => rfl

theorem indexSpace (i : Front) :
    2*indexSize i.a i.n+12*i.a.W≤i.space ∧
      2*indexSize i.a i.n+1+buildSpace i.a≤i.space := by
  have hs : indexSize i.a i.n≤16*i.a.W := full_index i.link
  have hn := i.link.space
  have hp : 0<i.n := i.pos
  unfold Front.space buildSpace; omega

theorem high_builder (h : BuildsLayers τ) :
    MakeHigh (fun i => constructCost i.a (τ i.a)) := by
  have hh (i : Subject) : i.n≤constructCost i.a (τ i.a) :=
    Nat.le_trans (count_budget i.link) (Nat.le_add_right ..)
  apply Front.makeHigh hh
  let a := fun i : Front => i.a
  let A := fun i : Front => i.A
  let z := fun i : Front => constructCost i.a (τ i.a)
  have p := Front.dataset
  have ha := p.index.mono (u:=z) (fun _ => Nat.le_add_right ..)
  apply ha.usingTable (b:=fun i => buildSpace i.a)
  · exact fun i => Nat.le_trans (indexSpace i).1 (Nat.le_add_left ..)
  · exact fun i => (indexSpace i).2
  · exact fun i => Nat.le_trans (full_index i.link)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 16≤8192))
        (Nat.le_trans (near_big _) (Nat.le_add_right ..)))
  · exact fun i => Nat.le_trans (cells_budget i.link) (Nat.le_add_right ..)
  intro J g f hf hc
  exact (Scoring.mk (p.pull hf) hc).build h

theorem assemble_layers (h : BuildsLayers τ) (c : Nat)
    (ht : ∀ i : Subject, layerCost i.a (τ i.a)≤c*i.simpleTime) :
    Assembler 0 := by
  have hm (i : Subject) : near i.a 10≤4*i.simpleTime := by
    have hz := Nat.le_trans (i.a.power (by decide : 10≤1024)) (Nat.le_trans i.a.strong i.a.BQ)
    exact Nat.le_trans (Nat.mul_le_mul i.link.space hz) (Nat.le_of_eq (Nat.mul_assoc ..))
  apply assemble simple_cost simple_fine
  apply (high_builder h).atTime (4+c+1)
  intro i
  have h₁ := ht i.toSubject; have h₂ := hm i.toSubject
  dsimp only [constructCost]
  rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul]
  omega

theorem simple_layers (h : BuildsLayers τ) (c : Nat)
    (ht : ∀ i : Subject, layerCost i.a (τ i.a)≤c*i.simpleTime) :
    Simple (fun _ => True) := (assemble_layers h c ht).simple

end RangeMode.AG
