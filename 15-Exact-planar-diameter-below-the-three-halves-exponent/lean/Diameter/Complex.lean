module

public import Diameter.Triangulate

@[expose] public section

/-!
# From witnessed triangles to a triangulation

Only a signed boundary rule is used to fill the polygon. An edge
with vertices in its open interval has a witness on the inside if
it is the closing rim edge, or if supplied a witness on the outside.
-/

namespace Diameter.Polygon

abbrev Set := Nat → Prop
abbrev Links := Set → Edges
abbrev Faces := Set → Nat → Nat → Nat → Prop

def Within (n : Nat) (s : Set) := ∀ i, s i → i < n

def segment (a b : Nat) : Set := fun i => a ≤ i ∧ i ≤ b

def four (a b c d : Nat) : Set := fun i => i = a ∨ i = b ∨ i = c ∨ i = d

def union (s t : Set) : Set := fun i => s i ∨ t i

def Backed (T : Faces) (s : Set) (a b : Nat) :=
  (∀ i, s i → a ≤ i ∧ i ≤ b) ∨
    (∃ i, i < a ∧ T s i a b) ∨ (∃ i, b < i ∧ T s a b i)

structure Complex (n : Nat) (E : Links) (T : Faces) : Prop where
  ends : ∀ {s a b}, E s a b → s a ∧ a < b ∧ s b
  sides : ∀ {s a b c}, a < b → b < c → T s a b c → E s a b ∧ E s b c ∧ E s a c
  clip : ∀ {s t a b}, E s a b → (∀ i, t i → s i) → t a → t b → E t a b
  join : ∀ {s t a b c}, a < b → b < c → T s a b c → T t a b c →
    T (union s t) a b c
  separate : ∀ {s a b c d}, a < b → b < c → c < d → E s a c → E s b d → False
  rim : ∀ {s a b}, Within n s → s a → s b → a < b →
    (∀ i, s i → a ≤ i ∧ i ≤ b) → E s a b
  front : ∀ {s a b}, Within n s → s a → s b →
    (∃ i, a < i ∧ i < b ∧ s i) → Backed T s a b →
    ∃ i, a < i ∧ i < b ∧ T s a i b

namespace Complex

variable {n a b c d i j l r : Nat} {s : Set} {E : Links} {T : Faces}
  (C : Complex n E T)

include C

/-- Move down through the two child intervals. A noncrossing edge
cannot straddle a pivot unless it is exactly the current root. -/
theorem descend {l r : Nat} (W : Within n s) (hl : s l) (hr : s r)
    (back : Backed T s l r) (lo : l ≤ a) (hi : b ≤ r)
    (edge : E s a b) (mid : ∃ i, a < i ∧ i < b ∧ s i) :
    ∃ i, a < i ∧ i < b ∧ T s a i b := by
  obtain ⟨i,ai,ib,si⟩ := mid
  obtain ⟨k,lk,kr,w⟩ := C.front W hl hr ⟨i,by omega,by omega,si⟩ back
  obtain ⟨left,right,_⟩ := C.sides lk kr w
  have sk := (C.ends left).2.2
  by_cases low : b ≤ k
  · exact descend W hl sk (.inr (.inr ⟨r,kr,w⟩)) lo low edge ⟨i,ai,ib,si⟩
  by_cases high : k ≤ a
  · exact descend W sk hr (.inr (.inl ⟨l,lk,w⟩)) high hi edge ⟨i,ai,ib,si⟩
  have la : ¬ l < a := fun e => C.separate e (by omega) (by omega) left edge
  have br : ¬ b < r := fun e => C.separate (by omega) (by omega) e edge right
  have ea : l = a := by omega
  have eb : r = b := by omega
  subst l r
  exact ⟨k,lk,kr,w⟩
termination_by r-l
decreasing_by all_goals omega

theorem cap (W : Within n s) (low : s l) (high : s r)
    (bounds : ∀ k, s k → l ≤ k ∧ k ≤ r)
    (edge : E s a b) (mid : ∃ i, a < i ∧ i < b ∧ s i) :
    ∃ i, a < i ∧ i < b ∧ T s a i b := by
  obtain ⟨ha,_,hb⟩ := C.ends edge
  exact C.descend W low high (.inl bounds) (bounds a ha).1 (bounds b hb).2 edge mid

/-- Every triangle in the graph has its own face, including triangles
that are not incident to the outer boundary. -/
theorem witnessed (W : Within n s) (low : s l) (high : s r)
    (bounds : ∀ k, s k → l ≤ k ∧ k ≤ r)
    (ab : E s a b) (bc : E s b c) (ac : E s a c) : T s a b c := by
  obtain ⟨_,x,sb⟩ := C.ends ab
  have y := (C.ends bc).2.1
  obtain ⟨j,aj,jc,t⟩ := C.cap W low high bounds ac ⟨b,x,y,sb⟩
  obtain ⟨u,v,_⟩ := C.sides aj jc t
  rcases Nat.lt_trichotomy j b with z|z|z
  · exact (C.separate aj z y ab v).elim
  · rwa [z] at t
  exact (C.separate x z jc u bc).elim

theorem filled (hi : r < n) : Filled (E (segment l r)) where
  separate x y z := C.separate x y z
  split {a b} edge gap := by
    obtain ⟨⟨la,_⟩,_,⟨_,br⟩⟩ := C.ends edge
    have W : Within n (segment l r) := by intro i h; unfold segment at h; omega
    obtain ⟨i,x,y,t⟩ := C.cap (l:=l) (r:=r) W ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      (fun _ => id) edge ⟨a+1,by omega,gap,by unfold segment; omega⟩
    obtain ⟨u,v,_⟩ := C.sides x y t
    exact ⟨i,x,y,u,v⟩

theorem segment_witness (hi : r < n) (ab : E (segment l r) a b)
    (bc : E (segment l r) b c) (ac : E (segment l r) a c) :
    T (segment l r) a b c := by
  obtain ⟨⟨la,_⟩,_,⟨_,cr⟩⟩ := C.ends ac
  have := (C.ends ac).2.1
  exact C.witnessed (l:=l) (r:=r) (by intro i h; unfold segment at h; omega)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (fun _ => id) ab bc ac

end Complex
end Diameter.Polygon
