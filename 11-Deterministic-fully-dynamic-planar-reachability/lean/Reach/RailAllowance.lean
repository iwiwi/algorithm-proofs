module
public import Reach.RailSelect

@[expose] public section

/-! Accounting for all ports, including repeated appearances of the same center in the edit journal. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
variable {B : List Nat} {x y z : Nat}

def scale (S T b) (z : Nat × Nat) := border S T z.1 z.2 + markup b
def perLevel (S R a b B) := available S R + countCap S R a b B * (baseFee R+1+markup b)
def queryCost (S R a b B) := planCost S R a b B + perLevel S R a b B

theorem tally_more (q : Nat → Nat) (m : Nat) (v : List Nat) :
    tally (fun i => q i+m) v = tally q v + v.length*m := by
  induction v with
  | nil => simp [tally_nil]
  | cons x l ih =>
    rw [tally_cons,ih,tally_cons,List.length_cons,Nat.succ_mul]
    omega

theorem tally_level (S T a b h B k) :
    tally (scale S T b) (slotsAt S T a b h B k) =
      tally (border S T k) (front S T a b h B k) + (front S T a b h B k).length*markup b := by
  rw [←tally_more]; simp [tally,scale,slotsAt,Function.comp_def]

theorem tally_over {X Y : Type} (q : X → Nat) (f : Y → List X) (L : List Y) (m : Nat)
    (h : ∀ i ∈ L, tally q (f i) ≤ m) :
    tally q (L.flatMap f) ≤ L.length*m := by
  induction L with
  | nil => simp [tally_nil]
  | cons x v ih =>
    rw [List.flatMap_cons,tally_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ z => h _ (.tail _ z))) (h _ (.head _))

theorem Ready.level_work (q : Ready S T R) (z : Legal S T B) (s : (ids S T h).length ≤ 1) (a b k) :
    tally (scale S T b) (slotsAt S T a b h B k) ≤ perLevel S R a b B := by
  rw [tally_level,perLevel,Nat.mul_add _ _ (markup b),←Nat.add_assoc]
  exact Nat.add_le_add (q.front_border z s ..) (Nat.mul_le_mul_right _ (q.front_bound z s ..))

theorem Ready.total_work (q : Ready S T R) (z : Legal S T B) (s : (ids S T h).length ≤ 1) (a b) :
    tally (scale S T b) (listAt S T a b h B) ≤ (h+1)*perLevel S R a b B := by
  have v := tally_over (scale S T b) (slotsAt S T a b h B) (List.range (h+1)) (perLevel S R a b B)
    (fun _ _ => q.level_work z s ..)
  rwa [List.length_range] at v

theorem cross_cost (S T a b h B) :
    (crossings S T a b h B).length ≤ tally (scale S T b) (listAt S T a b h B) := by
  rw [crossings]
  induction listAt S T a b h B with
  | nil => exact Nat.le_refl _
  | cons z l ih =>
    rw [List.flatMap_cons,List.length_append,tally_cons]
    change border S T z.1 z.2 + _ ≤ _
    simp only [scale] at *
    omega

end
end Reach.Rails
