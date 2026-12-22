module
public import Planar.QSignal

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical
variable {V D F : Type} {n f h m g : Nat} {A : Layout V D} {face : D → F}
  {w w' : D → Nat} {δ δ' : V → V → Nat} {a b v t x : V} {d e : D} {i j k l : Nat}

theorem signed_pair (ok : A.Valid face) (I : Index D h)
    (p r : D → Int) (z : A.Anti r) :
    pairSum I (fun d => p d - p (A.rev d)) r = 2 * pairSum I p r := by
  have one : ∀ d e, A.rev d = A.rev e → d = e :=
    fun d e h => by rw [←ok.dual d,h,ok.dual]
  have step (d) : (p d - p (A.rev d))*r d = p d*r d + p (A.rev d)*r (A.rev d) := by
    rw [z,Int.sub_mul,Int.mul_neg]
    omega
  let u d := p d*r d
  have q := add_rename I one u
  simp only [pairSum,step,add_plus]
  unfold u at q
  rw [q]
  omega

theorem path_pair (ok : A.Valid face) (I : Index D h) (w : D → Nat) (δ : V → V → Nat)
    (a v : V) (r : D → Int) (z : A.Anti r) :
    pairSum I (A.sent w δ a v) r = 2*field I A w δ r a v :=
  signed_pair ok I (A.flag w δ a v) r z

theorem crossing_anti (G : A.Sphere face n h f) (r s : F) : A.Anti (crossing G r s) :=
  Tree.antisym (A:=A.mirror face) _ _

theorem wind_fields (C : A.Model face n h f w δ) (L : A.Listing face m)
    (R : A.Listing face g) (i j : Nat) :
    let c := crossing C.G (face L.first) (face R.first)
    C.wind L R i j =
      2*(field C.G.darts A w δ c (L.point i) (R.point j) -
        pairSum C.G.darts (L.turn i) c + pairSum C.G.darts (R.turn j) c) := by
  let c := crossing C.G (face L.first) (face R.first)
  have q : A.Anti c := crossing_anti C.G _ _
  change pairSum _ _ c - pairSum _ _ c + pairSum _ _ c = _
  rw [path_pair C.G.toValid _ _ _ _ _ _ q]
  unfold acrossEdge
  rw [signed_pair C.G.toValid _ _ c q,signed_pair C.G.toValid _ _ c q]
  dsimp only [c]
  omega

namespace Model
variable (C : A.Model face n h f w δ) (R : A.Model face n h f w' δ')
include C

theorem field_zero (r : D → Int) (x : V) : field C.G.darts A w δ r x x = 0 := by
  apply add_zero
  intro d _
  have no : ¬A.Uses w δ x d x := by
    intro h
    rw [Uses,C.E.zero] at h
    have := C.c.positive d
    omega
  simp only [flag,light,ite_eq_right no,Int.zero_mul]

theorem field_bound (r : D → Int) {K : Nat} (limit : ∀ d, - (K:Int) ≤ r d ∧ r d ≤ K)
    (x y : V) : -(h*K : Int) ≤ field C.G.darts A w δ r x y ∧
      field C.G.darts A w δ r x y ≤ (h*K : Int) := by
  have p (d : D) :
      -(K:Int) ≤ A.flag w δ x y d*r d ∧ A.flag w δ x y d*r d ≤ K := by
    unfold flag light
    have := limit d
    split <;> simp only [Int.one_mul,Int.zero_mul] <;> omega
  have a := sum_le (xs:=C.G.darts.list) (p:=fun _ => -(K:Int))
    (q:=fun d => A.flag w δ x y d*r d) (fun d _ => (p d).1)
  have b := sum_le (xs:=C.G.darts.list) (p:=fun d => A.flag w δ x y d*r d)
    (q:=fun _ => (K:Int)) (fun d _ => (p d).2)
  rw [sum_const,Index.length,Int.mul_neg] at a
  rw [sum_const,Index.length] at b
  exact ⟨a,b⟩

include R in
theorem flags_equal (up : ∀ d, w d ≤ w' d) (eq : δ a b = δ' a b) :
    A.flag w δ a b = A.flag w' δ' a b := by
  funext d
  simp only [flag,←C.E.sent_pos C.G.toValid C.c,←R.E.sent_pos C.G.toValid R.c,
    C.E.same_path R.E up C.G C.c R.c eq]

include R in
theorem field_stable (up : ∀ d, w d ≤ w' d) (eq : δ a b = δ' a b) (r : D → Int) :
    field C.G.darts A w δ r a b = field C.G.darts A w' δ' r a b := by
  rw [field,C.flags_equal R up eq]
  rfl

end Model
end Planar.QCircuit.Layout
