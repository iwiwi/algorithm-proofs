module

public import Diameter.Sparse

@[expose] public section

/-!
# Components by minimum reachable vertex number
-/

namespace Diameter.Components

open Planar.QCircuit Cycles Seeded

variable {V D F : Type} {A : Layout V D} {face : D → F} {I : Index V n} {J : Index D h}
  {P : V → Prop} {p : V → Bool} {x y : V} {b : Int} {k : Nat}

def edges (A : Layout V D) (J : Index D h) (p : V → Bool) :=
  (J.list.filter fun d => p (A.vertex d) && p (A.End d)).map
    fun d => Edge.mk (A.vertex d) (A.End d) 0

def init (I : Index V n) : Seed V := fun x => some (code I x)

def labels (A : Layout V D) (I : Index V n) (J : Index D h) (p : V → Bool) (k : Nat) :=
  (run I (edges A J p) (init I) k).add (4*h+3)

def name (I : Index V n) (z : Array Int) (x : V) := (read I z x).toNat

def Same (A : Layout V D) (P : V → Prop) (name : V → Nat) :=
  ∀ x y, A.Component P x y ↔ P x ∧ P y ∧ name x = name y

def charge (n h k : Nat) := 4*h+3+fee n h k

theorem edge_iff (ok : ∀ x, p x = true ↔ P x) :
    net (edges A J p) x y b ↔
    ∃ d, P (A.vertex d) ∧ P (A.End d) ∧ A.vertex d = x ∧ A.End d = y ∧ b = 0 := by
  rw [net,edges,List.mem_map]
  constructor
  · rintro ⟨d,h,t⟩
    obtain ⟨a,b,c⟩ := Edge.mk.inj t
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
    exact ⟨d,(ok _).mp l,(ok _).mp r,a,b,c.symm⟩
  rintro ⟨d,l,r,rfl,rfl,rfl⟩
  exact ⟨d,List.mem_filter.mpr ⟨J.all _,Bool.and_eq_true_iff.mpr
    ⟨(ok _).mpr l,(ok _).mpr r⟩⟩,rfl⟩

theorem path (ok : ∀ x, p x = true ↔ P x) (z : Walk (net (edges A J p)) x y b) :
    b = 0 ∧ (P x → A.Component P x y) ∧ (P y → P x) := by
  induction z with
  | nil => exact ⟨rfl,Layout.Component.self A,id⟩
  | step e _ ih =>
    obtain ⟨d,h,q,rfl,rfl,rfl⟩ := (edge_iff ok).mp e
    refine ⟨by rw [Int.zero_add,ih.1],fun _ => ?_,fun _ => h⟩
    have c := ih.2.1 q
    exact ⟨h,c.2.1,fun _ a => (a d h q).trans (c.2.2 _ a)⟩

theorem ready (A : Layout V D) (I : Index V n) (J : Index D h) (p : V → Bool) :
    Ready (net (edges A J p)) (init I) where
  source x c e := by
    rw [init,Option.some.injEq] at e
    rw [←e]; omega
  costs x y c e := by
    obtain ⟨_,_,_,_,_,rfl⟩ := (edge_iff (P:=fun x => p x) (fun _ => Iff.rfl)).mp e
    omega
  full x := ⟨_,seed rfl⟩

theorem rep (ok : ∀ x, p x = true ↔ P x) (t : Seeded.Best (net (edges A J p)) (init I) x b)
    (hx : P x) : ∃ v, A.Component P x v ∧ b = (code I v : Int) := by
  obtain ⟨y,a,l,e,q,rfl⟩ := t.1
  have hit := path ok q
  have comp := hit.2.1 (hit.2.2 hx)
  refine ⟨y,⟨hx,comp.1,fun _ h => (comp.2.2 _ h).symm⟩,?_⟩
  rw [init,Option.some.injEq] at e
  rw [hit.1,Int.add_zero,←e]

theorem solve_dual (dual : ∀ d, A.rev (A.rev d) = d) (I : Index V n) (J : Index D h)
    (ok : ∀ x, p x = true ↔ P x) (cap : n+h < 2^k) :
    let z := labels A I J p k
    Same A P (name I z.out) ∧ (∀ x, name I z.out x < n) ∧ z.work ≤ charge n h k := by
  have len : (edges A J p).length ≤ h := by
    unfold edges
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq J.length)
  obtain ⟨best,work⟩ := Seeded.solve I (ready A I J p) (k:=k) (by omega)
  let z := (labels A I J p k).out
  have good (x : V) : Seeded.Best (net (edges A J p)) (init I) x (read I z x) := best x
  have mono (d : D) (a : P (A.vertex d)) (b : P (A.End d)) :
      read I z (A.End d) ≤ read I z (A.vertex d) := by
    have e : net (edges A J p) (A.vertex d) (A.End d) 0 :=
      (edge_iff ok).mpr ⟨d,a,b,rfl,rfl,rfl⟩
    simpa using (good (A.End d)).2 _ (more (good _).1 e)
  constructor
  · intro x y
    constructor
    · intro c
      have eq := c.2.2 (fun u => name I z x = name I z u) (by
        intro d u v
        have le := mono d u v
        have rev := mono (A.rev d) v (by rw [Layout.End,dual]; exact u)
        change read I z _ ≤ read I z (A.End d) at rev
        rw [Layout.End,dual] at rev
        simp only [name]
        rw [Int.le_antisymm le rev])
      exact ⟨c.1,c.2.1,Eq.mp eq rfl⟩
    rintro ⟨hx,hy,e⟩
    obtain ⟨u,xu,ux⟩ := rep ok (good x) hx
    obtain ⟨v,yv,vy⟩ := rep ok (good y) hy
    change (read I z x).toNat = (read I z y).toNat at e
    rw [ux,vy,Int.toNat_natCast,Int.toNat_natCast] at e
    have same := I.inj (show I.key u = I.key v from Fin.ext e)
    subst v
    exact ⟨hx,hy,fun _ h => (xu.2.2 _ h).trans (yv.2.2 _ h).symm⟩
  constructor
  · intro x
    have h := (good x).2 (code I x) (seed rfl)
    have b : code I x < n := (I.key x).isLt
    change (read I z x).toNat < n
    omega
  exact Nat.add_le_add_left
    (Nat.le_trans work (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left len _) _))) _

theorem solve (S : A.Valid face) (I : Index V n) (J : Index D h)
    (ok : ∀ x, p x = true ↔ P x) (cap : n+h < 2^k) :
    let z := labels A I J p k
    Same A P (name I z.out) ∧ (∀ x, name I z.out x < n) ∧ z.work ≤ charge n h k := solve_dual S.dual I J ok cap

end Diameter.Components
