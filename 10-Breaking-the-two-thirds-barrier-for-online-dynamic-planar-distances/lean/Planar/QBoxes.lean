module
public import Planar.QRectangles

@[expose] public section

namespace Planar.QBox
open Planar.QCircuit Planar.QCircuit.Layout Planar.QOrder Planar.Credit
open scoped Classical

variable {X Y : List Nat} {p : Plane} {b : Bands p} {i j k l r : Nat}

theorem Data.ends (a : Data b X Y) (u : i ∈ X) (v : k ∈ Y) (z : l ∈ Y)
    (first : ∀ y ∈ Y, k ≤ y) (last : ∀ y ∈ Y, y ≤ l) :
    stable b Y i (b.w i k) ↔ b.w i k = b.w i l := by
  constructor
  · exact fun q => (q l z).symm
  · intro h y t
    rcases Nat.eq_or_lt_of_le (first _ t) with e|e
    · rw [e]
    rcases Nat.eq_or_lt_of_le (last _ t) with f|f
    · rw [f,h]
    have := a.row i u k v y t e
    have := a.row i u y t l z f
    omega

theorem Data.check (a : Data b X Y) (u : i ∈ X) (v : k ∈ Y) (z : l ∈ Y)
    (first : ∀ y ∈ Y, k ≤ y) (last : ∀ y ∈ Y, y ≤ l) :
    mixed b Y i ↔ b.w i k ≠ b.w i l := by
  constructor
  · rintro ⟨x,m,y,n,_,q⟩ e
    have f := (a.ends u v z first last).mpr e
    exact q ((f x m).trans (f y n).symm)
  · exact fun ne => ⟨_,v,_,z,Nat.lt_of_le_of_ne (first _ z)
      (fun h => ne (congrArg _ h)),ne⟩

variable {V D F : Type} {n h f m g : Nat} {A : Layout V D} {face : D → F}
    {w : D → Nat} {δ : V → V → Nat} (C : A.Model face n h f w δ)
    (L : A.Listing face m) (R : A.Listing face g)

def inside (X : List Nat) (n : Nat) := ∀ i ∈ X, i < n

def paths (δ : V → V → Nat) (L : A.Listing face m) (R : A.Listing face g) : Plane :=
  fun i j k l => Meets δ (L.point i) (R.point k) (L.point j) (R.point l)

def depth (n : Nat) := n.log2+1

theorem inside.block (x : inside X n) : Block X id (depth n) :=
  Block.small x (Nat.le_of_lt Nat.lt_log2_self)

theorem reverse_meet (δ : V → V → Nat) (a b u v : V)
    (t : Meets (fun i j => δ j i) u a v b) : Meets δ a u b v := by
  obtain ⟨x,p,q⟩ := t
  exact ⟨x,by simp only [Via] at *;omega,by simp only [Via] at *;omega⟩

include C in
theorem diagonal (x : inside X m) : Diagonal (paths δ L L) X := by
  intro i hi j hj lt k hk l hl t q
  rcases q with u|u
  · exact C.single_face _ lt u t (x l hl)
  · exact reverse_meet _ _ _ _ _ (C.transpose.single_face L t u lt (x j hj))

include C in
theorem diagonal_cover (x : inside X m) :
    Cover X X (paths δ L L) (halves (depth m) X) ∧
    weight (halves (depth m) X) ≤ (m.log2+2)*(2*X.length) :=
  ⟨halves_cover x.block (diagonal C L x),halves_weight _ _⟩

noncomputable def band : Bands (paths δ L R) :=
  ⟨C.wind L R,C.wind L R 0 0⟩

theorem actual (ne : face L.first ≠ face R.first) (x : inside X m) (y : inside Y g) :
    Data (band C L R) X Y :=
  ⟨fun i _ _ _ _ u t => C.wind_column L R t (y _ u) i,
   fun _ v _ u => C.wind_three L R (x _ v) (y _ u),
   fun _ _ _ v t _ _ _ u e => C.facing L R ne t (x _ v) e (y _ u)⟩

noncomputable def annulus (X Y : List Nat) :=
  rectangles (band C L R) (depth g) X Y

theorem annulus_cover (ne : face L.first ≠ face R.first) (x : inside X m) (y : inside Y g) :
    Cover X Y (paths δ L R) (annulus C L R X Y) ∧
    weight (annulus C L R X Y) ≤ 6*(g.log2+2)*(X.length+Y.length) :=
  ⟨(actual C L R ne x y).cover y.block,(actual C L R ne x y).dimension y.block⟩

def AntiMonge (r : Box) (d : Nat → Nat → Nat) :=
  r.safe (fun i j k l => d i l + d j k ≤ d i k + d j l)

variable {L R}
include C in
theorem monge {S : List Box} (h : Cover X Y (paths δ L R) S) (b : Box) (q : b ∈ S) :
    AntiMonge b (fun i j => δ (L.point i) (R.point j)) :=
  fun _ a _ t l _ u _ v s => exchange C.E (h.safe _ q _ a _ t l _ u _ v s)

include C in
theorem additive {S : List Box} (h : Cover X Y (paths δ L R) S) (b : Box) (q : b ∈ S)
    (r : D → Int) :
    let d i j := δ (L.point i) (R.point j)
    let e i j := field C.G.darts A w δ r (L.point i) (R.point j)
    b.safe (fun i j k l => d i l + d j k = d i k + d j l → e i l + e j k = e i k + e j l) := by
  intro d e
  exact fun _ a _ t l _ u _ v s eq => C.exchange_field (h.safe _ q _ a _ t l _ u _ v s) eq r

end Planar.QBox
