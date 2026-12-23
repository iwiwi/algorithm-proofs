module

public import Diameter.Signed.Problem
public import Diameter.Price.RoundTrips

@[expose] public section

/-!
# Reporting the maximum and the complete eccentricity list
-/

namespace Diameter.Signed

open Planar.QCircuit Planar.Credit Meter

open Price Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int} {H : Graph X} {δ : X → X → Int}

def Profile (δ : X → X → Int) (p : X → Int) (a : X → Int) :=
  ∀ x z, z ≤ a x ↔ ∃ y, z ≤ δ x y - p y

def recover (p a : X → Int) (x : X) := a x + p x

def result (I : Index X n) (p : X → Int) (a : Meter (X → Int)) : Meter (Int × List Int) :=
  let r := recover p a.out
  let d := highest (fun x => ⟨r x,2⟩) I.list
  ⟨(d.out,I.list.map r),a.work+d.work+3*n+4⟩

theorem ecc (d : Realizes H δ) (x : X) (z : Int)
    (all : ∀ t, t ≤ z ↔ ∃ y, t ≤ δ x y) : IsEccentricity H x z := by
  refine ⟨fun y => ⟨_,(d x y).1,(all _).mpr ⟨y,Int.le_refl _⟩⟩,?_⟩
  obtain ⟨y,h⟩ := (all _).mp (Int.le_refl _)
  have e := Int.le_antisymm h ((all _).mpr ⟨y,Int.le_refl _⟩)
  exact ⟨y,e.symm ▸ d x y⟩

theorem recovery {p a : X → Int} (e : Profile δ p a) (x : X) (z : Int) :
    z ≤ recover p a x ↔ ∃ y, z ≤ δ x y+p x-p y := by
  unfold recover
  rw [show z ≤ a x+p x ↔ z-p x ≤ a x by omega,e]
  exact exists_congr fun y => by omega

theorem result_spec {D : Graph (Fin n)} {t : Fin n → Fin n → Int}
    {p : Fin n → Int} {a : Meter (Fin n → Int)} (x : Fin n)
    (d : Realizes D (fun i j => t i j+p i-p j))
    (e : Profile t p a.out) :
    let z := result (Index.fin n) p a
    IsReport D z.out.1 z.out.2 := by
  let I := Index.fin n
  let r := recover p a.out
  let m := highest (fun x => ⟨r x,2⟩) I.list
  have all (z : Int) : z ≤ m.out ↔ ∃ i j, z ≤ t i j+p i-p j := by
    refine (highest_spec _ _ (List.ne_nil_of_mem (I.all x))).trans ?_
    simp only [I.all,true_and,r,recovery e]
  have nonneg : 0 ≤ m.out := by
    have h := d x x
    have zero := h.2 0 (.nil _)
    by_cases q : t x x+p x-p x = 0
    · exact (all 0).mpr ⟨x,x,Int.le_of_eq q.symm⟩
    have w := h.1.append h.1
    have l := h.2 _ w
    dsimp only at l zero
    omega
  refine .inr ⟨nonneg,criterion d m.out all,r,?_,fun i => ecc d i _ (recovery e i)⟩
  change I.list.map r = _
  simp [I,Index.fin,Index.list]

theorem result_cost (I : Index X n) (p : X → Int) (a : Meter (X → Int)) (x : X) :
    (result I p a).work ≤ a.work+3*n+3*n+4 := by
  have h := highest_work (g:=fun x => ⟨recover p a.out x,2⟩)
    (List.ne_nil_of_mem (I.all x)) (d:=2) (fun _ _ => Nat.le_refl _)
  rw [I.length] at h
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h _) _) _

end Diameter.Signed
