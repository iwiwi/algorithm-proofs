module

public import Diameter.ChainEnd

@[expose] public section

/-!
# The three parts of the computation on a materialized hierarchy

The list concatenations have their own linear charge. Each level reads
the original support and its own groups, independently of the answers
at the other levels.
-/

namespace Diameter.Carve

open Planar.QCircuit Opening

variable {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {n h f k z t N H L M r d P C A : Nat} {o : Origin G}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {g last : Layer G}
  {gs : List (Layer G)} {rs : List Nat} {root : Patch G} {xs : List (Patch G)}

def concat {V : Type} (x y : Meter (Records V)) : Meter (Records V) :=
  ⟨x.out ++ y.out,x.work+y.work+x.out.length+3⟩

theorem concat_price {V : Type} {x y : Meter (Records V)}
    (p : expense x ≤ P) (q : expense y ≤ C) : expense (concat x y) ≤ 2*P+C+3 := by
  simp only [expense,concat,List.length_append] at *
  omega

structure Rates where
  global : Nat
  middle : Nat
  final : Nat
  terminal : Nat

def Rates.batch (p : Rates) (levels : Nat) :=
  p.terminal+8+(2*p.global+(2*flatFee p.middle levels+p.final+3)+3)

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (I : Index o.Point N) (cap : N ≤ 2^k)
  (a b : Sizes) (ca : Clear a n h f k) (cb : Clear b n h f k)
  (bonus : Reward o.Point)

variable [DecidableEq o.Point] [Inhabited o.Point]

def supply (z : Nat) (last : Layer G) : Meter (Supply o.Point k) :=
  let ds := Tiny.pack o (children last) k
  ⟨⟨N,I,cap,ds.out,Tiny.radius z a.W⟩,ds.work+4*last.length+2*(children last).length+7⟩

def batchLayers (z : Nat) (g : Layer G) (gs : List (Layer G)) (last : Layer G) :=
  let q := supply I cap a z last
  let x := outerLayer S tri ok a ca bonus (some q.out) g
  let y := middles S tri ok b cb bonus gs
  let w := leafLayer S I bonus ca.opening last
  (concat x (concat y w)).add (q.work+8)

def supplyPrice (k z l s : Nat) :=
  1+(2+Tiny.makePrice z k)*s+4*l+2*s+7

def CoveredCosts (o : Origin G) (face : Y → F) (a b : Sizes)
    (n h f H k z t A : Nat) (q : Supply o.Point k)
    (g : Layer G) (gs : List (Layer G)) (last : Layer G) (p : Rates) :=
  (∃ c, OuterLimits g face n h f H z t A c a (some q) ∧
    outerFee c (parents g).length (children g).length ≤ p.global) ∧
  (∀ l ∈ gs, Priced o face b n h f H k p.middle l) ∧
  (∃ P C, LeafLimits last o face n h f k q.v H z t q.R P C ∧
    gatherFee P C (parents last).length (children last).length ≤ p.final) ∧
  supplyPrice k z last.length (children last).length ≤ p.terminal

variable {a b bonus} {p : Rates}

theorem batch_spec (data : Costs o δ bonus a ht n h) (other : Costs o δ bonus b ht n h)
    (big : n+h+f+1 ≤ H) (wide : L*Layout.side z+1 ≤ t)
    (full : ∀ x, root.inside x) (kept : ∀ e, root.kept e)
    (top : parents g = [root]) (div : Refines r L 0 (height k) g)
    (chain : Chain root L M k r (height k) (children g) (rs++[z]) (gs++[last]))
    (lim : CoveredCosts o face a b n h f H k z t A (supply I cap a z last).out g gs last p) :
    let w := batchLayers S tri ok I cap a b ca cb bonus z g gs last
    Records.Valid (score δ bonus) w.out (fun _ _ => True) ∧ w.out.length ≤ p.batch gs.length ∧
      w.work ≤ p.batch gs.length := by
  obtain ⟨⟨c,hl,upper⟩,mid,⟨p₀,c₀,fin,lower⟩,term⟩ := lim
  have pad : h+h < 2^k := by have := ca.room;omega
  have world := Tiny.world (o:=o) S data.faith pad full kept chain.final
  have saved : (supply I cap a z last).work ≤ p.terminal :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Tiny.pack_cost S pad (fun u m => (chain.finish.small wide u m).1)) _) _) _) term
  obtain ⟨x,hx⟩ := outerLayer_spec S tri ok ca data big div hl
  obtain ⟨y,hy⟩ := middles_spec S tri ok cb other big mid
  obtain ⟨_,_,lastDiv,_⟩ := chain.finish
  obtain ⟨w,hw⟩ := leafLayer_spec S I ca.opening data cap big pad world lastDiv wide fin
  have time : expense (batchLayers S tri ok I cap a b ca cb bonus z g gs last) ≤
      p.batch gs.length := by
    unfold batchLayers
    rw [expense_add]
    exact Nat.add_le_add (Nat.add_le_add_right saved _) (concat_price
      (Nat.le_trans hx upper) (concat_price hy (Nat.le_trans hw lower)))
  refine ⟨(x.append (y.append w)).mono ?_,
    Nat.le_trans (Nat.le_add_left ..) time,Nat.le_trans (Nat.le_add_right ..) time⟩
  intro u v _
  by_cases q : present (children g) u v
  · exact .inr (chain.stepPairs q)
  exact .inl ⟨by rw [top]; exact ⟨_,List.mem_singleton_self _,full _,full _⟩,q⟩

end Diameter.Carve
