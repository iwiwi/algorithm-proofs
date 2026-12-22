module
public import Planar.QAnnulus

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical

variable {V D F : Type} {n f h m g : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v : V} {d e : D} {i j k l : Nat}

noncomputable def crossing (G : A.Sphere face n h f) (r s : F) :=
  (bfs G.toValid.mirror (full G.toValid.mirror) (fun _ => Iff.rfl) r).choose.current s

theorem crossing_sum (G : A.Sphere face n h f) (r s : F) (p : F → Int) :
    pairSum G.darts ((A.mirror face).grad p) (crossing G r s) = 2*(p s - p r) := by
  let t := bfs G.toValid.mirror (full G.toValid.mirror) (fun _ => Iff.rfl) r
  rw [pair_flip]
  exact (t.choose.pairing G.toValid.mirror G.darts p s).trans (by rw [t.choose_spec.1])

theorem crossing_unit (G : A.Sphere face n h f) (r s : F) (d : D) :
    -1 ≤ crossing G r s d ∧ crossing G r s d ≤ 1 := Tree.unit ..

namespace Model
variable (C : A.Model face n h f w δ) (L : A.Listing face m) (R : A.Listing face g)

/-- Doubled winding, including the source and target gap corrections.
    The first sum is additive along the path. -/
noncomputable def wind (i j : Nat) : Int :=
  let c := crossing C.G (face L.first) (face R.first)
  pairSum C.G.darts (A.sent w δ (L.point i) (R.point j)) c -
    pairSum C.G.darts (A.acrossEdge (L.turn i)) c +
    pairSum C.G.darts (A.acrossEdge (R.turn j)) c

theorem level_sum (p : i < j) (q : j < m) (v : V) (r s : F) :
    let c := crossing C.G r s
    pairSum C.G.darts (A.sent w δ (L.point i) v) c -
        pairSum C.G.darts (A.acrossEdge (L.turn i)) c -
      (pairSum C.G.darts (A.sent w δ (L.point j) v) c -
        pairSum C.G.darts (A.acrossEdge (L.turn j)) c) =
    2*(C.level L i j v s - C.level L i j v r) := by
  have t := crossing_sum C.G r s (C.level L i j v)
  rwa [C.level_grad L p q,pair_sub,pair_sub,pair_sub] at t

theorem wind_src (p : i < j) (q : j < m) (k : Nat) :
    C.wind L R i k - C.wind L R j k =
    2*C.level L i j (R.point k) (face R.first) := by
  have a := C.level_sum L p q (R.point k) (face L.first) (face R.first)
  dsimp only [wind]
  dsimp only at a
  rw [C.level_first] at a
  omega

theorem wind_dst (p : k < l) (q : l < g) (i : Nat) :
    C.wind L R i k - C.wind L R i l =
    2*C.transpose.level R k l (L.point i) (face L.first) := by
  have a := C.transpose.level_sum R p q (L.point i) (face L.first) (face R.first)
  rw [C.transpose.level_first] at a
  have z (s t : V) (c : D → Int) :
      pairSum C.G.darts (A.sent (w ∘ A.rev) (fun x y => δ y x) s t) c =
        -pairSum C.G.darts (A.sent w δ t s) c := by
    have e := pair_sub C.G.darts (fun _ => 0) (A.sent w δ t s) c
    have h : pairSum C.G.darts (fun _ => 0) c = 0 := add_zero _ _ (fun _ _ => Int.zero_mul _)
    have u : A.sent (w ∘ A.rev) (fun x y => δ y x) s t =
        (fun d => 0 - A.sent w δ t s d) := by
      funext d
      rw [sent_reverse C.G.toValid,Int.zero_sub]
    rw [u,e,h,Int.zero_sub]
  dsimp only [wind]
  dsimp only [transpose] at a ⊢
  rw [z,z] at a
  omega

theorem wind_row (p : i < j) (q : j < m) (k : Nat) :
    C.wind L R i k = C.wind L R j k ∨ C.wind L R i k = C.wind L R j k + 2 := by
  have := C.wind_src L R p q k
  have := C.level_bit L i j (R.point k) (face R.first)
  omega

theorem wind_column (p : k < l) (q : l < g) (i : Nat) :
    C.wind L R i k = C.wind L R i l ∨ C.wind L R i k = C.wind L R i l + 2 := by
  have := C.wind_dst L R p q i
  have := C.transpose.level_bit R k l (L.point i) (face L.first)
  omega

theorem wind_three (p : i < m) (q : k < g) :
    C.wind L R i k = C.wind L R 0 0 ∨
    C.wind L R i k = C.wind L R 0 0 - 2 ∨ C.wind L R i k = C.wind L R 0 0 - 4 := by
  have s : C.wind L R 0 0 = C.wind L R i 0 ∨ C.wind L R 0 0 = C.wind L R i 0 + 2 := by
    by_cases e : i = 0
    · exact .inl (by rw [e])
    · exact C.wind_row L R (by omega) p 0
  have t : C.wind L R i 0 = C.wind L R i k ∨ C.wind L R i 0 = C.wind L R i k + 2 := by
    by_cases e : k = 0
    · exact .inl (by rw [e])
    · exact C.wind_column L R (by omega) q i
  omega

end Model
end Planar.QCircuit.Layout
