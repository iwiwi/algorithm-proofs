module

public import Coord.Budget
public import Coord.DuoPlay
public import Coord.SettlePair
public import Coord.PairPool
public import Coord.Opposite
public import Coord.Shared
public import Coord.Exception
public import Coord.Fresh

/-! # Requests from the future and realizations at a boundary -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

/-!
A degree-one token is stamped at consumption. An undecided U turns
into X at a pool contact and T everywhere else. In the latter case,
and for R and C, the future step supplies a cone of mass s.
An H has its guard supplied by its own birth.
-/

inductive Stamp where
  | H | R | U
  deriving DecidableEq

def Stamp.tag : Stamp → Simple
  | .H => .H
  | .R => .R
  | .U => .T

theorem Stamp.one (k : Stamp) : k.tag.degreeOne = true := by cases k <;> rfl

/-- The status of a single promise after base colors have been fixed. -/
inductive Job (S : Nat) where
  | A | W | K
  | one (k : Stamp) (i : Fin S)
  | C (i : Fin S)
  | marked (k : Bool)

inductive Port (α : Type) where
  | null
  | free
  | pair (high : Bool)
  | done
  | due (low : Bool) (j : α)

def Port.flip {α : Type} (o : Bool) : Port α → Port α
  | .pair h => .pair (sign o h)
  | .due h j => .due (sign o h) j
  | .null => .null
  | .free => .free
  | .done => .done

theorem Port.flip_twice {α : Type} (a : Port α) (o : Bool) :
    (a.flip o).flip o = a := by cases a <;> simp [flip,sign_sign]

theorem Port.flip_false {α : Type} (a : Port α) : a.flip false = a := by cases a <;> rfl

abbrev Task (S : Nat) := Port (Job S)
abbrev Request (S : Nat) := Option (Guard S)

variable {S : Nat} {c : Scope S} {o : Bool} {i : Fin S} {J : Guard S}
variable {k : Stamp} {q : Request S} {j : Job S} {a : Task S} {A : Cell S} {I : Offer S}

def unitBank (k : Stamp) (i : Fin S) (J : Guard S) : Bank S := fun τ =>
  1000*τ i + if k = .H then fee J τ else -(2*fee J τ)

def coneBank (i : Fin S) (J : Guard S) : Bank S := fun τ => 100*τ i-12*fee J τ

def unitOffer (k : Stamp) (i : Fin S) (J : Guard S) (c : Scope S) (o : Bool) :=
  simple k.tag (J.bit c o) (unitBank k i J)

def coneOffer (i : Fin S) (J : Guard S) (c : Scope S) (o : Bool) :=
  simple .C (J.bit c o) (coneBank i J)

def topOffer (J : Guard S) (c : Scope S) (o : Bool) :=
  simple .K (J.bit c o) (fee J)

def ask (k : Stamp) (J : Guard S) : Request S := if k = .H then none else some J

def Job.need (c : Scope S) (o : Bool) : Job S → Request S → Prop
  | .one .R i, some J | .one .U i, some J | .C i, some J => Cone c o i J
  | .one .R _, none | .C _, none => False
  | _, none => True
  | _, some _ => False

def need (c : Scope S) (o : Bool) : Task S → Request S → Prop
  | .due h j => j.need c (sign o h)
  | _ => fun q => q = none

inductive Job.gives (c : Scope S) (o : Bool) : Job S → Request S → Offer S → Prop
  | A {Y : Obs S} (hy : Good c o Y) :
      gives c o .A none (unlimited Y)
  | W {Y : Obs S} {J : Guard S} (hy : Good c o Y) (hj : J.Fits c o s)
      (he : ∀ x, J.bit c o x ≤ Y x) :
      gives c o .W none (promoted Y J)
  | K {J : Guard S} (hj : J.Fits c o (3/4)) :
      gives c o .K none (topOffer J c o)
  | H {i : Fin S} {J : Guard S} (hj : Inner c o i J) :
      gives c o (.one .H i) none (unitOffer .H i J c o)
  | R {i : Fin S} {J : Guard S} (hj : Cone c o i J) :
      gives c o (.one .R i) (some J) (unitOffer .R i J c o)
  | T {i : Fin S} {J : Guard S} (hj : Cone c o i J) :
      gives c o (.one .U i) (some J) (unitOffer .U i J c o)
  | X {i : Fin S} {x : Private S} (hx : x.Ready c o) :
      gives c o (.one .U i) none (conditional x o)
  | C {i : Fin S} {J : Guard S} (hj : Cone c o i J) :
      gives c o (.C i) (some J) (coneOffer i J c o)
  | fault (k : Bool) : gives c o (.marked k) none (Coordinated.marked k)

inductive gives (c : Scope S) (o : Bool) : Task S → Request S → Cell S → Prop
  | null : gives c o .null none .null
  | free : gives c o .free none .free
  | pair (h : Bool) : gives c o (.pair h) none (.pair h)
  | done {Y : Obs S} (hy : Good c o Y) : gives c o .done none (.done Y)
  | due (h : Bool) {j : Job S} {q : Request S} {I : Offer S}
      (hi : j.gives c (sign o h) q I) : gives c o (.due h j) q (.due h I)

theorem request_one (k : Stamp) (hj : Cone c o i J) :
    Job.need c o (.one k i) (ask k J) := by
  cases k with
  | H => trivial
  | R | U => exact hj

theorem Job.need.next (h : j.need c o q) : j.need c.next o q := by
  cases j <;> cases q <;> try exact h
  case one.none k i => cases k <;> exact h
  case one.some k i H => cases k <;> first | exact h | exact Cone.next h
  all_goals exact Cone.next h

theorem Job.need.back (h : j.need c.next o q) (hc : c.complete) : j.need c o q := by
  cases j <;> cases q <;> try exact h
  case one.none k i => cases k <;> exact h
  case one.some k i H => cases k <;> first | exact h | exact Cone.back h hc
  all_goals exact Cone.back h hc

theorem need.back (h : need c.next o a q) (hc : c.complete) : need c o a q := by
  cases a <;> first | exact h | exact Job.need.back h hc

theorem Job.gives.next (h : j.gives c o q I) : j.gives c.next o q I := by
  cases h with
  | A hy => exact .A hy.next
  | W hy hj he => exact .W hy.next hj.next (by rw [Guard.bit_next]; exact he)
  | K hj => simpa only [topOffer,Guard.bit_next] using Job.gives.K hj.next
  | H hj => simpa only [unitOffer,Guard.bit_next] using Job.gives.H hj.next
  | R hj => simpa only [unitOffer,Guard.bit_next] using Job.gives.R hj.next
  | T hj => simpa only [unitOffer,Guard.bit_next] using Job.gives.T hj.next
  | X hx => exact .X hx.next
  | C hj => simpa only [coneOffer,Guard.bit_next] using Job.gives.C hj.next
  | fault k => exact .fault k

theorem gives.next (h : gives c o a q A) : gives c.next o a q A := by
  cases h with
  | done hy => exact .done hy.next
  | due v hi => exact .due v hi.next
  | _ => constructor

theorem sign_lo (o : Bool) : sign o true = !o := by cases o <;> rfl
theorem sign_hi (o : Bool) : sign o false = o := by cases o <;> rfl

theorem need.reflect (h : need c o a q) : need c false (a.flip o) q := by cases a <;> exact h
theorem need.unreflect (h : need c false (a.flip o) q) : need c o a q := by cases a <;> exact h

theorem gives.reflect (h : gives c o a q A) : gives c false (a.flip o) q (A.reflect o) := by
  cases h with
  | null => exact .null
  | free => exact .free
  | pair v => exact .pair _
  | done hy => exact .done hy.phys
  | due v hi => exact .due _ hi

theorem gives.unreflect (h : gives c false (a.flip o) q A) : gives c o a q (A.reflect o) := by
  cases a <;> simp only [Port.flip] at h <;> cases h
  · exact .null
  · exact .free
  · simp only [Cell.reflect,sign_sign]; exact .pair _
  · exact .done (Good.present (by assumption) o)
  · simp only [Cell.reflect,sign_sign]; exact .due _ (by assumption)

theorem gives.high {j : Job S} (h : gives c o (.due false j) q A) :
    ∃ I, A = .due false I ∧ j.gives c o q I := by
  cases h with
  | due _ h => rw [sign_hi] at h; exact ⟨_,rfl,h⟩

theorem gives.low {j : Job S} (h : gives c o (.due true j) q A) :
    ∃ I, A = .due true I ∧ j.gives c (!o) q I := by
  cases h with
  | due _ h => rw [sign_lo] at h; exact ⟨_,rfl,h⟩

theorem Job.gives.high (h : j.gives c o q I) :
    Coordinated.gives c o (.due false j) q (.due false I) :=
  .due false (by rw [sign_hi]; exact h)

theorem Job.gives.low (h : j.gives c (!o) q I) :
    Coordinated.gives c o (.due true j) q (.due true I) :=
  .due true (by rw [sign_lo]; exact h)

theorem need.high (h : need c o (.due false j) q) : j.need c o q := by
  simpa only [need,sign_hi] using h

theorem need.low (h : need c o (.due true j) q) : j.need c (!o) q := by
  simpa only [need,sign_lo] using h

theorem Job.need.high (h : j.need c o q) : Coordinated.need c o (.due false j) q := by
  simp only [Coordinated.need,sign_hi]; exact h

theorem Job.need.low (h : j.need c (!o) q) : Coordinated.need c o (.due true j) q := by
  simp only [Coordinated.need,sign_lo]; exact h

theorem Job.need.cone (h : Job.need c o (.C i) q) : ∃ G, q = some G ∧ Cone c o i G := by
  cases q with
  | none => contradiction
  | some G => exact ⟨G,rfl,h⟩

theorem Job.gives.fire (h : j.gives c o q I) : Good c o I.fire := by
  cases h with
  | A hy | W hy _ _ => exact hy
  | K hj => exact hj.good
  | H hj => exact hj.1.good
  | R hj | T hj | C hj => exact hj.1.good
  | X hx => exact hx.good
  | fault => exact Good.const _ _ _

theorem Job.gives.floor (h : j.gives c o q I) (τ : Tax S)
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 100000) : -100000000 ≤ I.reserve τ := by
  have hn : ∀ i, 0 ≤ τ i := fun i => (hτ i).1
  have hu (J : Guard S) : 0 ≤ fee J τ ∧ fee J τ ≤ 300000 := ⟨fee_nn J hn,fee_bound _ hτ⟩
  cases h with
  | A => exact (by decide +kernel : -(100000000:Rat) ≤ 0)
  | W _ hg _ => exact Rat.le_trans (by decide +kernel : -(100000000:Rat) ≤ 0) (fee_nn _ hn)
  | K hj => exact Rat.le_trans (by decide +kernel : -(100000000:Rat) ≤ 0) (fee_nn _ hn)
  | @H i J _ | @R i J _ | @T i J _ =>
    have := hn i; have := hu J
    simp [unitOffer,simple,unitBank]; grind
  | X hx => exact Rat.le_trans (by decide +kernel : -(100000000:Rat) ≤ 0) (hn _)
  | @C i J _ =>
    have := hn i; have := hu J; simp only [coneOffer,simple,coneBank]; grind
  | fault k =>
    simp only [Coordinated.marked,simple]; cases k <;> decide +kernel

theorem gives.safe (h : gives c false a q A) : A.Safe c := by
  cases h with
  | done hy => exact ⟨fun _ _ => by change -(100000000:Rat) ≤ 0; decide +kernel,hy⟩
  | due v hi => exact ⟨hi.floor,hi.fire⟩
  | _ => exact ⟨fun _ _ => by change -(100000000:Rat) ≤ 0; decide +kernel,trivial⟩

theorem Job.gives.one_view (hg : Cone c o i J) (h : Job.gives c o (.one k i) (ask k J) I) :
    ∃ G, I = unitOffer k i G c o ∧ G.Fits c o k.tag.bias ∧
      (k = .H → ∀ x, G.bit c o x ≤ seed i c o x) ∧ (k ≠ .H → G=J) ∧
      (∀ x, G.bit c o x ≤ J.bit c o x) := by
  cases k with
  | H =>
    cases h with
    | H hj =>
      exact ⟨_,rfl,hj.1,fun _ => hj.2,fun h => (h rfl).elim,fun x => bool_le_chain (hj.2 x) (hg.2 x)⟩
  | R =>
    cases h
    exact ⟨J,rfl,hg.1,by simp,fun _ => rfl,fun _ => Bool.le_refl _⟩
  | U =>
    cases h
    exact ⟨J,rfl,hg.1,by simp,fun _ => rfl,fun _ => Bool.le_refl _⟩

end Coordinated
