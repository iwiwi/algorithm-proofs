module

public import Diameter.LeafLabels

@[expose] public section

/-!
# Precomputing the internal exceptions

There is one exceptional computation per retained vertex, independent
of the number of vertices of the parent. Each other query only needs
a rank, a table read, and the shift of its profile.
-/

namespace Diameter.Tiny.Data

open Names Meter Planar.QCircuit

variable {V U : Type} [Inhabited V] {G : Graph V} {xs : List (Data V)}
  {δ : V → V → Int} {t R z n k : Nat} {src : U → V}

variable (d : Data V) (s : Sheet U) (bonus : Reward V)
  (I : Index U n) (back : V → U)

def exception (x : V) : Meter (U × Int) :=
  let i := back x
  let b := s.code i
  let h := d.maximum s b.tag (some x) b.initial (bonus.fromSource x)
  ⟨(i,h.out),h.work+8⟩

def exceptions :=
  let r := batch d.points (d.exception s bonus back)
  (Scatter.build I Prod.fst r.out).add (r.work+2)

def exceptionFee (n k z t : Nat) :=
  1+(2+(maximumFee z t+8))*z + 2 + Scatter.fee n k z

def lookupLabel (p : Array Labels.Table) (r : List (U × Int)) (src : U → V) (x : U) :
    Meter Int :=
  match r with
  | [] =>
    let a := Labels.get (read p (s.code x).tag).out (bonus.wanted (src x))
    ⟨bonus.gain (s.code x).initial+a.out,18+a.work⟩
  | y::_ => ⟨y.2,6⟩

def answers (src : U → V) : Meter (U → Meter Int) :=
  let r := d.exceptions s bonus I back
  let p := tabulate s.count (fun i => d.packed s i bonus)
  ⟨fun x => lookupLabel s bonus p.out (r.out x) src x,r.work+p.work+4⟩

def answerFee (n k z t R : Nat) :=
  exceptionFee n k z t + (1+(packedFee z t+3)*leafTypes t R)+4

variable {d s} (p : d.points ≠ []) (q : d.ports ≠ []) (size : d.Size z t R)
  (left : ∀ x ∈ d.points, src (back x) = x)
  (right : ∀ x, back (src x) = x)
  (ok : s.Right d.ports.length (d.weight δ src))

include p q size in
theorem exceptions_cost (cap : n ≤ 2^k) :
    (d.exceptions s bonus I back).work ≤ exceptionFee n k z t := by
  let e := d.exception s bonus back
  have h : (batch d.points e).work ≤ 1+(2+(maximumFee z t+8))*z :=
    Nat.le_trans (batch_cost (f:=e) (fun x _ => Nat.add_le_add_right
      (maximum_work s _ p q size _ _ _) _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.points) _)
  have l : (batch d.points e).out.length ≤ z := by rw [batch_length];exact size.points
  refine Nat.add_le_add (Nat.add_le_add_right h _)
    (Nat.le_trans (Scatter.cost cap I Prod.fst (batch d.points e).out) ?_)
  unfold Scatter.fee
  extend_count

theorem exception_mem {x : U} {e : U × Int} :
    e ∈ (d.exceptions s bonus I back).out x ↔
    (∃ v ∈ d.points, (d.exception s bonus back v).out = e) ∧ e.1 = x :=
  Scatter.mem.trans (and_congr_left' (batch_mem _))

include p size left right ok in
theorem answers_correct (a : World G xs) (metric : Realizes G δ) (m : d ∈ xs) (x : U) (Z : Int) :
    Z ≤ ((d.answers s bonus I back src).out x).out ↔
      ∃ y ∈ d.points, Z ≤ score δ bonus (src x) y := by
  dsimp only [answers,lookupLabel]
  split
  next nil =>
    have out : src x ∉ d.points := by
      intro h
      have z := (exception_mem (d:=d) (s:=s) bonus I back (x:=x)).mpr
        ⟨⟨_,h,rfl⟩,right x⟩
      rw [nil] at z
      contradiction
    rw [tabulate_read (ok.mem x),(packed_spec s bonus p size _ _).1]
    exact maximum_spec s (bonus.fromSource (src x)) p a metric m ok x none out Z
  next e es eq =>
    have mem : e ∈ (d.exceptions s bonus I back).out x := by rw [eq];exact List.mem_cons_self
    obtain ⟨⟨v,h,rfl⟩,u⟩ := (exception_mem bonus I back).mp mem
    change back v = x at u
    subst x
    have z' := maximum_spec s (bonus.fromSource v) p a metric m ok (back v) (some v)
      (show src (back v) = v ∧ v ∈ d.points from ⟨left _ h,h⟩) Z
    simpa only [exception,shift,Option.isSome_some,ite_true,Reward.gain,Int.mul_zero,Int.zero_add,score,left _ h] using z'

include p q size ok left right in
theorem answers_spec (a : World G xs) (metric : Realizes G δ) (m : d ∈ xs)
    (cap : n ≤ 2^k) (small : s.count ≤ leafTypes t R) :
    let r := d.answers s bonus I back src
    (∀ x Z, Z ≤ (r.out x).out ↔ ∃ y ∈ d.points, Z ≤ score δ bonus (src x) y) ∧
      (∀ x, (r.out x).work ≤ 18+Labels.fee z) ∧ r.work ≤ answerFee n k z t R := by
  refine ⟨answers_correct bonus I back p size left right ok a metric m,?_,?_⟩
  · intro x
    dsimp only [answers,lookupLabel]
    split
    · dsimp only
      rw [tabulate_read (ok.mem x)]
      exact Nat.add_le_add_left (packed_spec s bonus p size _ _).2 _
    dsimp only; omega
  have v := tabulate_work (n:=s.count) (g:=fun i => d.packed s i bonus)
    (fun i _ => packed_work s bonus p q size _)
  exact Nat.add_le_add_right (Nat.add_le_add (exceptions_cost bonus I back p q size cap)
    (Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _))) _

end Diameter.Tiny.Data
