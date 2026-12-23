module

public import Diameter.LocalDistances
public import Diameter.RotationTable

@[expose] public section

/-!
# Explicit seeded networks on a numbered vertex set

A position has an optional nonnegative initial price. The sparse
list may contain zero costs. Compute minimum initial price plus
distance, assuming each destination is reachable from some seed.
-/

namespace Diameter.Seeded

open Planar.QCircuit

structure Edge (V : Type) where
  src : V
  dst : V
  cost : Int
  deriving Inhabited

abbrev Seed (V : Type) := V → Option Int

def net (es : List (Edge V)) : Graph V := fun x y c => ⟨x,y,c⟩ ∈ es

def Candidate (G : Graph V) (s : Seed V) (x : V) (a : Int) :=
  ∃ y c l, s y = some c ∧ Walk G y x l ∧ a = c+l

def Best (G : Graph V) (s : Seed V) (x : V) (a : Int) :=
  Candidate G s x a ∧ ∀ b, Candidate G s x b → a ≤ b

structure Ready (G : Graph V) (s : Seed V) : Prop where
  source : ∀ y c, s y = some c → 0 ≤ c
  costs : ∀ x y c, G x y c → 0 ≤ c
  full : ∀ x, ∃ a, Candidate G s x a

structure Labels (G : Graph V) (s : Seed V) (d : V → Int) : Prop where
  nonneg : ∀ x, 0 ≤ d x
  start : ∀ x c, s x = some c → d x ≤ c
  move : ∀ x y c, G x y c → d y ≤ d x + c
  link : ∀ x, s x = some (d x) ∨ ∃ y c, G y x c ∧ d y < d x ∧ d x = d y+c

variable {V : Type} {G : Graph V} {s : Seed V} {x y : V}
  {a b c : Int} {n : Nat} {d : V → Int}

theorem seed (h : s x = some a) : Candidate G s x a :=
  ⟨x,a,0,h,.nil _,(Int.add_zero a).symm⟩

theorem more (p : Candidate G s x a) (e : G x y c) : Candidate G s y (a+c) := by
  obtain ⟨z,l,r,i,u,rfl⟩ := p
  exact ⟨z,l,r+c,i,u.append (.one e),Int.add_assoc ..⟩

theorem Ready.nonnegative (r : Ready G s) (p : Candidate G s x a) : 0 ≤ a := by
  obtain ⟨y,c,l,i,u,rfl⟩ := p
  exact Int.add_nonneg (r.source _ _ i) (u.nonnegative r.costs)

theorem Ready.best (r : Ready G s) (x : V) : ∃ a, Best G s x a := by
  obtain ⟨a,z⟩ := r.full x
  have eq : (a.toNat : Int) = a := Int.toNat_of_nonneg (r.nonnegative z)
  obtain ⟨k,p,lo⟩ := Planar.least_witness (fun t => Candidate G s x (t : Int))
    (show Candidate G s x (a.toNat : Int) by rwa [eq])
  refine ⟨k,p,fun b u => ?_⟩
  have h := r.nonnegative u
  have t := lo b.toNat (by rwa [Int.toNat_of_nonneg h])
  omega

theorem Ready.labels (r : Ready G s) (pos : ∀ x y c, G x y c → 0 < c)
    (ok : ∀ x, Best G s x (d x)) : Labels G s d := by
  have first (x c) (i : s x = some c) := (ok x).2 _ (seed i)
  have last (x y c) (e : G x y c) := (ok y).2 _ (more (ok x).1 e)
  refine ⟨fun x => r.nonnegative (ok x).1,first,last,?_⟩
  intro x
  obtain ⟨y,c,l,u,p,e⟩ := (ok x).1
  let predecessor y a := (∃ b, s y = some b ∧ b ≤ a) ∨
    ∃ z w, G z y w ∧ d z + w ≤ a
  have q := p.snoc_induction (fun z a => d z ≤ c+a ∧ predecessor z (c+a))
    ⟨by rw [Int.add_zero]; exact first _ _ u,.inl ⟨c,u,by omega⟩⟩ (by
      intro z b f t ih g
      have := last _ _ _ g
      have := ih.1
      exact ⟨by omega,.inr ⟨z,t,g,by omega⟩⟩)
  rcases q.2 with ⟨b,h,le⟩|⟨z,w,h,le⟩
  · have eq := Int.le_antisymm (first _ _ h) (by omega)
    exact .inl (by rwa [eq])
  have := last _ _ _ h
  have := pos _ _ _ h
  exact .inr ⟨_,_,h,by omega,by omega⟩

theorem Labels.best (p : Labels G s d) (x : V) : Best G s x (d x) := by
  constructor
  · induction x using WellFounded.induction (measure fun y => (d y).toNat).wf with
    | h x ih =>
    rcases p.link x with h|⟨y,c,e,l,t⟩
    · exact seed h
    rw [t]
    have gt : (d y).toNat < (d x).toNat := by have := p.nonneg y; omega
    exact more (ih y gt) e
  rintro _ ⟨y,c,l,h,m,rfl⟩
  apply m.snoc_induction (fun z a => d z ≤ c+a)
  · simpa using p.start y c h
  intro _ _ _ _ a g
  have := p.move _ _ _ g
  omega

def scaled (n : Nat) (G : Graph V) : Graph V :=
  fun x y z => ∃ c, G x y c ∧ z = c * (n+1 : Nat) + 1

def biased (n : Nat) (s : Seed V) : Seed V :=
  fun x => (s x).map (fun c => c * (n+1 : Nat))

theorem scale_walk (n : Nat) (p : Walk G x y a) : ∃ c, Walk (scaled n G) x y c := by
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | step e _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.step ⟨_,e,rfl⟩ p⟩

theorem Ready.positive (r : Ready G s) (n : Nat) (x y : V) (z : Int)
    (q : scaled n G x y z) : 0 < z := by
  obtain ⟨c,e,rfl⟩ := q
  have := Int.mul_nonneg (r.costs _ _ _ e) (Int.natCast_nonneg (n+1))
  omega

theorem Ready.stretch (r : Ready G s) (n : Nat) : Ready (scaled n G) (biased n s) where
  source y b h := by
    obtain ⟨c,t,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Int.mul_nonneg (r.source _ _ t) (Int.natCast_nonneg (n+1))
  costs x y c e := Int.le_of_lt (r.positive n x y c e)
  full x := by
    obtain ⟨_,y,c,l,h,p,_⟩ := r.full x
    obtain ⟨t,q⟩ := scale_walk n p
    exact ⟨_,y,c * (n+1 : Nat),_,by simp [biased,h],q,rfl⟩

end Diameter.Seeded
