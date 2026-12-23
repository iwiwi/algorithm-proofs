module

public import Diameter.Traces
public import Diameter.Balls

@[expose] public section

/-!
# Polynomially many bounded integer profiles

Encode each normalized coordinate by all integer thresholds in its
range. The dimension argument applies even when the marked list has
repetitions, the centers repeat, or we restrict to a subset of centers.
-/

namespace Diameter.Trace

variable {X : Type} {xs : List X} {ls : List Nat} {k : Nat} {bit : X → Nat → Bool}

theorem Full.four (h : Full bit xs ls) (nd : ls.Nodup) (big : 4 ≤ ls.length)
    (valid : ∀ i ∈ ls, i < k) :
    ∃ index : Nat → Nat, (∀ i, i < 4 → index i < k) ∧
    ∀ P : Nat → Prop, ∃ x ∈ xs, ∀ i, i < 4 → (bit x (index i) = true ↔ P i) := by
  classical
  let index (i : Nat) := if h : i < ls.length then ls[i] else 0
  have mem (i : Nat) (hi : i < 4) : index i ∈ ls := by
    have small : i < ls.length := by omega
    simp only [index,small,↓reduceDIte]
    exact List.getElem_mem small
  have inj (i j : Nat) (hi : i < 4) (hj : j < 4) : index i = index j → i = j := by
    have a : i < ls.length := by omega
    have b : j < ls.length := by omega
    simp only [index,a,b,↓reduceDIte,nd.getElem_inj]
    exact id
  refine ⟨index,fun i hi => valid _ (mem i hi),?_⟩
  intro P
  let z (j : Nat) := decide (∃ i, i < 4 ∧ index i = j ∧ P i)
  obtain ⟨x,m,e⟩ := h z
  refine ⟨x,m,?_⟩
  intro i hi
  rw [e _ (mem i hi)]
  simp only [z,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,eq,p⟩
    exact inj _ _ hj hi eq ▸ p
  exact fun p => ⟨i,hi,rfl,p⟩

end Diameter.Trace

namespace Diameter.Profiles

open Planar.QCircuit

variable {V D F X : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {G : Graph V} {δ : V → V → Int} {xs : List X}

def length (R : Nat) := 2*R+1

def ofPair (R i : Nat) (t : Int) := i*length R + (t+R).toNat

def index (R k : Nat) := k / length R

def threshold (R k : Nat) := ((k % length R : Nat) : Int) - R

def encode (v : X → Nat → Int) (R : Nat) (x : X) (k : Nat) :=
  decide (v x (index R k) ≤ threshold R k)

def relative (δ : V → V → Int) (center : X → V) (site : Nat → V) (x : X) (i : Nat) :=
  δ (center x) (site i) - δ (center x) (site 0)

theorem coordinates {i R m : Nat} {t : Int} (small : i < m) (bound : t.natAbs ≤ R) :
    ofPair R i t < m * length R ∧ index R (ofPair R i t) = i ∧
      threshold R (ofPair R i t) = t := by
  have range : (t+R).toNat < length R := by unfold length; omega
  have pos : 0 < length R := by omega
  have := Nat.mul_le_mul_right (length R) small
  rw [Nat.succ_mul] at this
  unfold ofPair index threshold
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt range,Nat.zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt range]
    omega

variable {R m : Nat} {v : X → Nat → Int} {x y : X}

def Bounded (v : X → Nat → Int) (R m : Nat) (x : X) :=
  ∀ i, i < m → (v x i).natAbs ≤ R

theorem recover (left : Bounded v R m x) (right : Bounded v R m y)
    (same : Trace.Agree (encode v R) (m*length R) x y) :
    ∀ i, i < m → v x i = v y i := by
  intro i hi
  obtain ⟨a,b,c⟩ := coordinates hi (left _ hi)
  obtain ⟨d,e,f⟩ := coordinates hi (right _ hi)
  have l := same _ a
  have r := same _ d
  simp only [encode,b,c,e,f,Int.le_refl,decide_true] at l r
  exact Int.le_antisymm (of_decide_eq_true r) (of_decide_eq_true l.symm)

/-- The fixed reference contributes one more mark. After doubling
all lengths its biased cost is odd. Moving the witness radius by
one can flip just this mark, independently of the other four. -/
theorem reference (sphere : A.Sphere face n h f) (dist : Realizes G δ)
    (draw : Drawn G A) (site : Nat → V) (b : Nat → Int) (root : V)
    (traces : ∀ P : Nat → Prop, ∃ u, ∀ i, i < 4 →
      (Balls.cost δ site b u i ≤ δ u root ↔ P i)) : False := by
  classical
  let H : Graph V := fun x y z => ∃ t, G x y t ∧ z = 2*t
  have up {x y c} (w : Walk G x y c) : Walk H x y (2*c) := by
    induction w with
    | nil => rw [Int.mul_zero];exact .nil _
    | step p _ ih => rw [Int.mul_add];exact .step ⟨_,p,rfl⟩ ih
  have down {x y c} (w : Walk H x y c) : ∃ t, Walk G x y t ∧ c = 2*t := by
    induction w with
    | nil => exact ⟨_,.nil _,by decide⟩
    | step p _ ih =>
      obtain ⟨_,a,rfl⟩ := p
      obtain ⟨_,q,rfl⟩ := ih
      exact ⟨_,.step a q,by rw [Int.mul_add]⟩
  have real : Realizes H (fun x y => 2*δ x y) := by
    intro x y
    refine ⟨up (dist _ _).1,fun z w => ?_⟩
    obtain ⟨t,q,rfl⟩ := down w
    have := (dist _ _).2 _ q
    dsimp only
    omega
  have planar : Drawn H A := by
    rintro x y c ⟨_,q,_⟩
    exact draw _ _ _ q
  apply Balls.no_shatter sphere real planar (fun i => if i < 4 then site i else root)
    (fun i => if i < 4 then 2*b i else 1)
  intro P
  obtain ⟨u,h⟩ := traces P
  refine ⟨u,2*δ u root + (if P 4 then 1 else 0),?_⟩
  intro i hi
  by_cases w : i < 4
  · rw [←h i w]
    simp only [Balls.cost,ite_eq_left w]
    split <;> omega
  have : i = 4 := by omega
  subst i
  simp only [Balls.cost,show ¬ (4 : Nat) < 4 from by decide,ite_false]
  split <;> rename_i q <;> simp only [q,iff_false,iff_true] <;> omega

theorem dimension (sphere : A.Sphere face n h f) (dist : Realizes G δ)
    (draw : Drawn G A) (xs : List X) (center : X → V) (site : Nat → V) (R m : Nat) :
    Trace.Dim (encode (relative δ center site) R) xs (m*length R) 3 := by
  intro ls nd valid full
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨sel,_,obtainTrace⟩ := full.four nd big valid
  apply reference sphere dist draw (fun i => site (index R (sel i)))
    (fun i => -threshold R (sel i)) (site 0)
  intro P
  obtain ⟨x,_,eq⟩ := obtainTrace P
  refine ⟨center x,?_⟩
  intro i hi
  rw [←eq _ hi,encode,decide_eq_true_eq]
  unfold relative Balls.cost
  dsimp only
  omega

theorem count (sphere : A.Sphere face n h f) (dist : Realizes G δ) (draw : Drawn G A)
    (center : X → V) (site : Nat → V) (R m : Nat)
    (range : ∀ x ∈ xs, Bounded (relative δ center site) R m x)
    (unique : xs.Pairwise (fun x y => ∃ j, j < m ∧
      relative δ center site x j ≠ relative δ center site y j)) :
    xs.length ≤ (m*length R+1)^3 := by
  apply Trace.bound (dimension sphere dist draw xs center site R m)
  apply unique.imp_of_mem
  intro x y mx my ne h
  obtain ⟨j,jm,bad⟩ := ne
  exact bad (recover (range x mx) (range y my) h j jm)

/-- Reachability in both directions controls the normalized profile of
every center, regardless of how its shortest paths meet the boundary. -/
theorem by_walks (dist : Realizes G δ) (center : X → V) (site : Nat → V)
    (closeness : ∀ j, j < m → ∃ a b, Walk G (site 0) (site j) a ∧
      Walk G (site j) (site 0) b ∧ a ≤ R ∧ b ≤ R) :
    Bounded (relative δ center site) R m x := by
  intro j small
  obtain ⟨a,b,l,r,u,v⟩ := closeness j small
  have := dist.walk l (center x)
  have := dist.walk r (center x)
  unfold relative; omega

end Diameter.Profiles
