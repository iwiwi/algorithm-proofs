module
public import Planar.RFieldPath
public import Planar.SPlane

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout RExtension QBox

variable {V D F : Type} {n f h m g pad cap : Nat} {A : Layout V D} {face : D → F}
    {w : D → Nat} {δ : V → V → Nat} {i j k l : Nat} {s t : F}

structure Compass (G : A.Sphere face n h f) (s t : F) extends Sign A where
  sum : ∀ p, pairSum G.darts ((A.mirror face).grad p) val = 2*(p t - p s)

namespace Compass
variable {G : A.Sphere face n h f}

noncomputable def tree (G : A.Sphere face n h f) (u : (A.mirror face).Tree) (t : F) :
    Compass G u.root t where
  val := u.current t
  anti := Tree.antisym (A:=A.mirror face) _ _
  unit := Tree.unit u t
  sum p := (pair_flip ..).trans (u.pairing G.toValid.mirror G.darts p t)

variable (r : Compass G s t)
    (C : A.Model face n h f w δ) (L : A.Listing face m) (R : A.Listing face g)

noncomputable def turn (L : A.Listing face m) (i : Nat) :=
  pairSum G.darts (L.turn i) r.val

noncomputable def angle (i j : Nat) : Int :=
  pairSum C.G.darts (A.sent w δ (L.point i) (R.point j)) r.val -
    pairSum C.G.darts (A.acrossEdge (L.turn i)) r.val +
    pairSum C.G.darts (A.acrossEdge (R.turn j)) r.val

theorem formula (i j : Nat) (same : G = C.G) : r.angle C L R i j =
      2*(field C.G.darts A w δ r.val (L.point i) (R.point j) -
        r.turn L i + r.turn R j) := by
  subst G
  rw [angle,path_pair C.G.toValid _ _ _ _ _ _ r.anti]
  unfold acrossEdge turn
  rw [signed_pair C.G.toValid _ _ _ r.anti,signed_pair C.G.toValid _ _ _ r.anti]
  omega

theorem read (c : A.Code pad cap) (p : D → Nat)
    (B : A.Model face n h f (c.weight p) δ) (same : G = B.G)
    {σ : V → V → Nat} (e : A.Distances ((grow c h r.toSign).weight p) σ)
    (i j : Nat) :
    RExtension.wind pad h (δ (L.point i) (R.point j)) (σ (L.point i) (R.point j))
      (r.turn L i) (r.turn R j) = r.angle B L R i j := by
  rw [r.formula B L R i j same,RExtension.wind,RExtension.read _ c p B.G B.E e]

theorem level {r : Compass C.G s t} (a : i < j) (b : j < m) (v : V) :
    pairSum C.G.darts (A.sent w δ (L.point i) v) r.val -
        pairSum C.G.darts (A.acrossEdge (L.turn i)) r.val -
      (pairSum C.G.darts (A.sent w δ (L.point j) v) r.val -
        pairSum C.G.darts (A.acrossEdge (L.turn j)) r.val) =
    2*(C.level L i j v t - C.level L i j v s) := by
  have z := r.sum (C.level L i j v)
  rwa [C.level_grad L a b,pair_sub,pair_sub,pair_sub] at z

variable (q : Compass C.G (face L.first) (face R.first))

theorem row (a : i < j) (b : j < m) (k : Nat) :
    q.angle C L R i k - q.angle C L R j k = C.wind L R i k - C.wind L R j k := by
  have z := level C L (r:=q) a b (R.point k)
  rw [C.level_first] at z
  rw [C.wind_src L R a b]
  unfold angle;omega

theorem col (a : k < l) (b : l < g) (i : Nat) :
    q.angle C L R i k - q.angle C L R i l = C.wind L R i k - C.wind L R i l := by
  have z := level C.transpose R (r:=q) a b (L.point i)
  rw [C.transpose.level_first] at z
  have y (s t : V) : pairSum C.G.darts (A.sent (w ∘ A.rev) (fun x y => δ y x) s t) q.val =
        -pairSum C.G.darts (A.sent w δ t s) q.val := by
    have e := pair_sub C.G.darts (fun _ => 0) (A.sent w δ t s) q.val
    have h : pairSum C.G.darts (fun _ => 0) q.val = 0 := add_zero _ _ (fun _ _ => Int.zero_mul _)
    have u : A.sent (w ∘ A.rev) (fun x y => δ y x) s t =
        (fun d => 0 - A.sent w δ t s d) := by
      funext d
      rw [sent_reverse C.G.toValid,Int.zero_sub]
    rw [u,e,h,Int.zero_sub]
  rw [C.wind_dst L R a b]
  dsimp only [Model.transpose] at z ⊢
  rw [y,y] at z
  unfold angle;omega

theorem difference (a : i < m) (b : j < g) :
    q.angle C L R i j - q.angle C L R 0 0 = C.wind L R i j - C.wind L R 0 0 := by
  have x : q.angle C L R 0 j - q.angle C L R i j = C.wind L R 0 j - C.wind L R i j := by
    rcases Nat.eq_zero_or_pos i with z|z
    · rw [z];omega
    exact q.row C L R z a _
  have y : q.angle C L R 0 0 - q.angle C L R 0 j = C.wind L R 0 0 - C.wind L R 0 j := by
    rcases Nat.eq_zero_or_pos j with z|z
    · rw [z];omega
    exact q.col C L R z b _
  omega

noncomputable def band : QBox.Bands (paths δ L R) :=
  ⟨q.angle C L R,q.angle C L R 0 0⟩

theorem good {X Y : List Nat} (ne : face L.first ≠ face R.first)
    (x : inside X m) (y : inside Y g) : Data (q.band C L R) X Y := by
  unfold band;constructor
  · intro i _ k _ l v p
    have := q.col C L R p (y _ v) i
    have := C.wind_column L R p (y _ v) i
    dsimp only;omega
  · intro i u k v
    have := q.difference C L R (x _ u) (y _ v)
    have := C.wind_three L R (x _ u) (y _ v)
    dsimp only;omega
  · intro i _ j u a k _ l v b eq
    apply C.facing L R ne a (x _ u) b (y _ v)
    have := q.row C L R a (x _ u) k
    have := q.col C L R b (y _ v) j
    dsimp only at eq;omega

end Compass
end Planar.SCPU
