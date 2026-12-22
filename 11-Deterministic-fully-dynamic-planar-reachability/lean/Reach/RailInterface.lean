module
public import Reach.RailAllowance

@[expose] public section

/-! After enumeration all per-entry access costs are totalled over the actual list of frontier keys. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Foil.Sheet} {T : I → Foil.Tags} {B C L : I → List Nat}
  {x y z i j k n m a b h R : I → Nat} {f g : I → Flux.Signal Nat}
variable {P : I → List Nat} {D : I → Bank} {Z : I → Overlay}

structure Listed (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags)
    (R a b h : I → Nat) (B : I → List Nat) : Prop extends Survey Γ S T R a b h B where
  keys : Quick Γ (fun x => listAt (S x) (T x) (a x) (b x) (h x) (B x))
  tiny : TinyCost Γ h
  pos : ∀ x, 0 < b x

namespace Listed
variable (q : Listed Γ S T R a b h B)
include q

theorem overall : Soft Γ (fun x => tally (scale (S x) (T x) (b x))
    (listAt (S x) (T x) (a x) (b x) (h x) (B x)))
    (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) :=
  (((q.tiny.sum (tinyConst Γ 1)).multiplied
    (fun x => perLevel (S x) (R x) (a x) (b x) (B x))).weaken (fun x =>
      (q.good x).total_work (q.legal x) (q.top x) ..)).boost (fun _ => Nat.le_add_left ..)

theorem length : Soft Γ (fun x => (listAt (S x) (T x) (a x) (b x) (h x) (B x)).length)
    (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) :=
  q.overall.weaken (fun _ => tally_length ..)

theorem get (p : Link Γ Δ π) :
    Listed Δ (fun j => S (π j)) (fun j => T (π j)) (fun j => R (π j)) (fun j => a (π j))
      (fun j => b (π j)) (fun j => h (π j)) (fun j => B (π j)) :=
  ⟨q.toSurvey.get p,p.get q.keys,Soft.reindex p q.tiny,fun _ => q.pos _⟩

theorem rows :
    Makes Γ (fun x => crossings (S x) (T x) (a x) (b x) (h x) (B x))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
  apply (q.keys.concatMap (op:=fun i x => fringe (S i) (T i) x.1 x.2)
    (w:=fun i => scale (S i) (T i) (b i)) ?_ (fun _ _ _ => Nat.le_add_right ..)).slow q.overall
  intro J Δ π x p m y
  exact ((q.toCache.get p).counts y.first (fun i => (listing.mp (m i)).1) y.second
    (fun i => (q.good _).comes (front_iff.mp (listing.mp (m i)).2).1)).first.cost _

theorem read_list (d : Quick Γ D) (w : Quick Γ Z) :
    Makes Γ (fun x => fetched (D x) (Z x) (S x) (T x) (a x) (b x) (h x) (B x))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) :=
  (q.keys.map (m:=fun i (x : Nat × Nat) => read (D i) (Z i) x.1 x.2) (fun _ _ _ p _ y =>
    quick_read (p.get d) (p.get w) y.first y.second)).slow q.length

theorem weight_sum (s : ∀ x, Correct (S x) (T x) (f x) (B x) (a x) (b x) (h x+1) (D x) (Z x)) :
    Soft Γ (fun x => tally Relay.weight
      (fetched (D x) (Z x) (S x) (T x) (a x) (b x) (h x) (B x)))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
  let v i (x : Nat × Nat) := Relay.weight (read (D i) (Z i) x.1 x.2)
  have w : Soft Γ (fun i => tally (v i) (listAt (S i) (T i) (a i) (b i) (h i) (B i)))
      (fun x => queryCost (S x) (R x) (a x) (b x) (B x)) := by
    apply Soft.chain _ q.overall
    apply Soft.tally q.keys
    intro J Δ π x p m t
    have l j := (listing.mp (m j)).1
    have h j := front_iff.mp (listing.mp (m j)).2
    have r j := (q.good _).comes (h j).1
    have z := (q.toCache.get p).station t.first l t.second r
    have g j := s _ _ (Nat.lt_succ_of_le (l j)) _ (r j) (h j).2
    simp only [v,g]
    exact z.count (fun j => f (π j)) (p.get q.pins).bound
      (fun j => promoted (h j).2 (q.pos _))
  exact w.weaken (by intro; simp [tally,v,fetched,Function.comp_def])
end Listed

end
end Reach.Rails
