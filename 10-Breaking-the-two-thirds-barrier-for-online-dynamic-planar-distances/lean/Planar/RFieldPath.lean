module
public import Planar.RExtension

@[expose] public section

namespace Planar.RExtension
open Planar.QCircuit Planar.QCircuit.Layout

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f pad cap : Nat}
   {w : D → Nat} {δ : V → V → Nat} {x y : V} {d : D}

variable (M : A.Model face n h f w δ) (r : Sign A)

noncomputable def path := field M.G.darts A w δ r.val

theorem step (q : A.StepTo w δ y d) :
    path M r (A.vertex d) y = r.val d + path M r (A.End d) y := by
  let t := M.tree y
  have up := ((M.directed y).step _).mp q
  have a := path_pair M.G.toValid M.G.darts w δ (A.vertex d) y _ r.anti
  have b := path_pair M.G.toValid M.G.darts w δ (A.End d) y _ r.anti
  rw [M.E.sent_eq (M.directed y),Tree.current_step _ up.1,Tree.parent,up.2,
    pair_add,pair_pulse M.G.toValid,r.anti] at a
  rw [M.E.sent_eq (M.directed y)] at b
  unfold path;omega

theorem limit (x y : V) : -(h:Int) ≤ path M r x y ∧ path M r x y ≤ (h:Int) := by
  simpa [path] using M.field_bound r.val (K:=1) (by simpa using r.unit) x y

theorem slack (p : 0 < pad) (x y : V) (d : D) :
    (pad:Int)*(path M r x y - r.val d - path M r (A.End d) y) < (radix pad h:Int) := by
  have q := limit M r x y
  have b := limit M r (A.End d) y
  have a := r.unit d
  have c : path M r x y - r.val d - path M r (A.End d) y ≤ ((2*h+1:Nat):Int) := by omega
  have t := Int.mul_le_mul_of_nonneg_left c (show 0 ≤ (pad:Int) by omega)
  unfold radix
  rw [Int.natCast_add,Int.natCast_one,Int.natCast_mul pad]
  omega

theorem verify {u : D → Nat} {σ : V → V → Nat} (E : A.Distances w δ) (E' : A.Distances u σ)
    (b : V → Int) (y : V) (empty : b y = 0)
    (le : ∀ d, b (A.vertex d) ≤ u d + b (A.End d))
    (eq : ∀ d, A.StepTo w δ y d → b (A.vertex d) = u d + b (A.End d)) (x : V) :
    (σ x y:Int) = b x := by
  apply Int.le_antisymm
  · let P t := b t < (σ t y:Int)
    have step (d) (s : A.StepTo w δ y d) : P (A.vertex d) → P (A.End d) := by
      have := eq _ s
      have := E'.forward d y
      unfold P; omega
    apply Int.le_of_not_gt
    intro h
    have g : b y < (σ y y:Int) := (E.path (P:=P) (z:=y) step h).2.1
    rw [empty,E'.zero] at g; omega
  · let P t := (σ t y:Int) < b t
    have step (d) (s : A.StepTo u σ y d) : P (A.vertex d) → P (A.End d) := by
      have := le d
      unfold StepTo at s
      unfold P; omega
    apply Int.le_of_not_gt
    intro h
    have g : (σ y y:Int) < b y := (E'.path (P:=P) (z:=y) step h).2.1
    omega

theorem compare (P : 0 < pad) (d : D) (y : V) :
    (radix pad h:Int)*δ (A.vertex d) y + (pad:Int)*path M r (A.vertex d) y ≤
    (radix pad h:Int)*w d + (pad:Int)*r.val d +
      ((radix pad h:Int)*δ (A.End d) y + (pad:Int)*path M r (A.End d) y) := by
  by_cases tight : A.StepTo w δ y d
  · rw [step M r tight,tight,Int.natCast_add]; grind
  have a : δ (A.vertex d) y + 1 ≤ w d + δ (A.End d) y := by
    have := M.E.forward d y; unfold StepTo at tight; omega
  have u := Nat.mul_le_mul_left (radix pad h) a
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at u
  have t := slack M r P (A.vertex d) y d
  rw [Int.mul_sub,Int.mul_sub] at t
  simp only [←Int.natCast_mul]
  omega

theorem extended (c : A.Code pad cap) (p : D → Nat)
    (G : A.Sphere face n h f) {δ σ : V → V → Nat}
    (E : A.Distances (c.weight p) δ) (E' : A.Distances ((grow c h r).weight p) σ)
    (x y : V) :
    (σ x y:Int) = (radix pad h:Int)*δ x y + (pad:Int)*field G.darts A (c.weight p) δ r.val x y := by
  let B : A.Model face n h f (c.weight p) δ := ⟨G,E,c.canonical p⟩
  apply verify E E' (fun t => (radix pad h:Int)*δ t y + (pad:Int)*path B r t y) y _ _ _ x
  · simp [E.zero,path,B.field_zero]
  · intro d
    rw [raised]
    exact compare B r c.pos d y
  · intro d t
    rw [raised,step B r t,t,Int.natCast_add]
    grind


def digit (pad h base plus : Nat) : Int :=
  ((plus:Int) - (radix pad h:Int)*base) / (pad:Int)

theorem read (c : A.Code pad cap) (p : D → Nat)
    (G : A.Sphere face n h f) {δ σ : V → V → Nat}
    (E : A.Distances (c.weight p) δ) (E' : A.Distances ((grow c h r).weight p) σ)
    (x y : V) :
    digit pad h (δ x y) (σ x y) = field G.darts A (c.weight p) δ r.val x y := by
  have z : (pad:Int) ≠ 0 := by have := c.pos; omega
  rw [digit,extended r c p G E E',(show ∀ a b : Int, a+b-a=b by intros;omega),Int.mul_ediv_cancel_left _ z]

def wind (pad h base plus : Nat) (a b : Int) := 2*(digit pad h base plus - a + b)

noncomputable def shift {m : Nat} (G : A.Sphere face n h f)
    (L : A.Listing face m) (s t : F) (i : Nat) :=
  pairSum G.darts (L.turn i) (crossing G s t)

theorem wind_from_pair {m g : Nat} (c : A.Code pad cap) (p : D → Nat)
    (L : A.Listing face m) (R : A.Listing face g) {δ σ : V → V → Nat}
    (B : A.Model face n h f (c.weight p) δ)
    (E' : A.Distances ((grow c h (cut B.G (face L.first) (face R.first))).weight p) σ)
    (i j : Nat) :
    let s := face L.first
    let t := face R.first
    wind pad h (δ (L.point i) (R.point j)) (σ (L.point i) (R.point j))
      (shift B.G L s t i) (shift B.G R s t j) = B.wind L R i j := by
  dsimp only
  rw [wind_fields,wind,read _ c p B.G B.E E']
  rfl

end Planar.RExtension
